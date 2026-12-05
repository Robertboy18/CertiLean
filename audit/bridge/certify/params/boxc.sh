#!/usr/bin/env bash
# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Authors: Robert Joseph George
#
# audit/bridge/certify/params/boxc.sh: THE BOX AT ONE ROW.
# One Rocq run: params/check-c4link.sh of this tree (HEAD, clean) with C4_BOX = a
# Fail-mode import of release/BoxProbe.lean's closure over the certify step and C4_BOX_ROWS = the row,
# then the row's imported names, its answer and Print Assumptions.  The row's <tag>_release
# (ReleaseBox_<M>.v) is the row's instance of the ONE theorem over every program,
# ReleaseMake.ReleaseAt(P, AB).release_checked (release/ReleaseMake.v), through
# ReleaseRow_<M>.<tag>_release_checked: never a second statement.  Box moves from 0 of 14 (0 of 29 at
# the sets t4 and t4q1) only on that compile, and only with nothing admitted and no axiom in the chain:
# the row's Print Assumptions goes through check_assumptions.py in fail mode against
# trusted-compiled.txt (check-c4link.sh's Box block).  Run it as
#   cd <tree> && LEAN_NUM_THREADS=4 BOXC_CDIR=<compose directory> BOXC_CL=<compose log> \
#     BOXC_BB=<the Box run directory> BOXC_BL=<the Box run's log> BOXC_ROW=Certify1_tone \
#     bash audit/bridge/certify/params/boxc.sh
# and dry-run it first with BOXC_DRY=1 (no Rocq compile, no copy).
# Env:
#   BOXC_BB    the Box run directory (required): rocq/BoxImport.vo when the Box run compiled the one module, else
#              seg64.py's chain rocq/S000.v[o]..S<last>.v[o] with seg/plan.json; c4/ImportStep.vo is the
#              step the import was compiled over (BOXC_STEP overrides);
#   BOXC_BL    the Box run's log (required for a chain): "run end ... 0 files not reached, last passed
#              CertBox.S<last>; admitted: none;" with S<last> the plan's last file, and "<x>-seg: end ...,
#              seg64 exit 0" (BOXC_SEGEND overrides that pattern: '^bx: end .*, EXIT 0$' for the Box run's bx,
#              '^h4: end .*, EXIT 0$' for h4); the plan's files are S<k0>.. after a reused prefix
#              S000..S<k0-1>, k0 plan.json's "k0", else BOXC_K0 (h4: 2, from its log's "decision: reuse
#              S001"), else 0;
#   BOXC_ROW   the row (default Certify1_tone: the first fragment-form row of certify's table, and
#              ToneEntry's row, the one entry certificate compose itself checks);
#   BOXC_SET   the row set (default certify; t4 or t4q1: a set row, at BOXC_SNAP, the set's quarter's
#              snapshot as check-t4.sh's SNAP, and over that quarter's step, run by check-t4.sh all;
#              BOXC_BB is then an import of the set's own probe, params/S/release/BoxProbe.lean, over
#              that step: box-export.sh with BOX_SET=S; an import over the certify step does not load
#              over a quarter's step, and the step check names it);
#   BOXC_CL    the compose log (required),
#              BOXC_CSTART its start time (default 2026-11-16T04:18:22Z), BOXC_CDIR its compose directory
#              (required); the certify set only.  Every compose output
#              boxc reads must be newer than the start and, once the log has its "HH:MM:SSZ EXIT n" line,
#              not newer than that end (a later compose in the same directory rewrites them all).  This
#              tree must be the compose's commit but for its own files (audit/bridge/certify/params/,
#              audit/bridge/certify/tests/ and *.md): C0 emits the C of THIS tree's library over
#              the compose's certify bridge modules, and ALL and C4 are built from this tree's audit/ over
#              the compose's outputs.  The commit is the log's "compose <name> in <BOXC_CDIR> at <sha>"
#              line (compose.sh), else its "asmbridge: repository: <BOXC_CDIR>, HEAD
#              <sha>" line;
#   BOXC_BRIDGE a saved certify bridge: a cp -a of an earlier compose's
#              build/bridge/certify/compose whose ImportStep.vo is the Box run's step, for a compose whose own
#              ImportStep.vo is not (Rocq output is not byte-reproducible: a later compose's step is a new file, and
#              the Box run's chain loads over its own step, a0422421f194, only).  Used only when its every source file
#              (each file but the compiled .vo/.vos/.vok/.glob/.aux and log/) is the compose's byte for byte,
#              out/bind-digests.txt up to the proof exports' sha256 (its statement-closure digests equal),
#              with the same .vo list, against BOXC_CL's bridge after its "certify bridge: ok": the saved
#              .vo files are then a compile of the compose tree's bridge sources over the Box run's step; C4 is built
#              HERE over it (the compose's c4 is compiled over the compose's step), ALL is the compose's
#              (it requires no Bridge module);
#   BOXC_STAGE=fe the front-end stage alone (the certify set): every check but the Box run's import (its
#              chain, axioms and names), then ALL and C4 as below, and J/fe.txt, the manifest of their inputs
#              (audit/'s tree hash, the plugin, CompCert and Rocq, the md5 of every bridge and C0 file);
#              exit 0 on "boxc: fe: ok".  Its J (BOXC_J; use another than the row job's) is then
#   BOXC_FE    for the row job: when the row job's own inputs give the same manifest, its ALL and C4 are the
#              fe stage's copies (the same inputs, compiled once: no C0 run and no ALL or C4 build in the
#              job, and with BOXC_C0=job no root either), else they are built as below;
#   BOXC_C0=job C0 in this job (the certify set): compose/run.sh's C0 block (diff-asm.sh,
#              wrap-run.sh, tests/wrap-run-duplicate.sh, as "C0 wrappers") runs in this tree (its
#              build/frontend; lake build --no-build first: C0 emits the C of the tree's library) over a
#              cp -a of the compose's build/bridge/certify/lean after "certify bridge: ok" (the certify block's
#              bridge modules, EmitRows.lean's input), with the compose's helper exports after "helper
#              export equality: ok"; ALL and C4 are then built here over those C0 outputs, and the
#              manifest is of their inputs (the tree's hash, the Lean toolchain, the three ccomp, the plugin,
#              CompCert, Rocq, the bridge, the certify bridge modules and the helper exports), so a row job
#              with BOXC_FE compares it before any C0.  That row job takes the fe stage's copy of the helper
#              exports when each of its files is still the compose's, byte for byte, and the compose added
#              no .c, .s or Export*.v since (the compose's later blocks add files there: one compose added 368,
#              its Adm*, Ctor* and PA_* checks and their assumptions-*.txt; only check-asmbridge.sh
#              reads the directory here, and only Export<X>.v, *.c and <X>.s).  Default compose: C0's
#              outputs are the compose's;
#   BOXC_CTIME the limit of the row file's compile (default 900 s); BOXC_J the work directory (default
#              build/boxc of this tree, gitignored);
#   BOXC_DRY=1 every check of the inputs in order, each line named "dry: ok" or "dry: MISSING", without
#              stopping at the first, and no Rocq compile and no copy (the step's md5 is read in the
#              compose directory); exit 0 ("dry: ready") or 3 with the missing inputs.
# The certify set's inputs, each a cp -a from a compose block that shows ok:
#   the bridge: BOXC_CDIR/build/bridge/certify/compose after "certify bridge: ok" (or BOXC_BRIDGE, checked
#     against it); its ImportStep.vo must be the Box run's step (the import loads over that step only);
#   ALL: BOXC_CDIR/build/bridge/certify/asmbridge-gate/all after "asmbridge: ok"; before that line, built
#     HERE by params/check-asmbridge.sh (as compose/run.sh's asmbridge block) over a cp -a of the C0
#     outputs (build/frontend/asm/pinned, build/frontend/include, "C0 wrappers: ok") and the
#     helper exports (build/helper-exports, "helper export equality: ok"); every file of each copy
#     newer than the compose's start and not newer than its end (a compose that died part way leaves its
#     files beside an older compose's: one compose's build/frontend/c held the files of two earlier ones);
#   C4: BOXC_CDIR/build/frontend/c4 after "front end at every row: ok" (without
#     BOXC_BRIDGE); before that line, or with BOXC_BRIDGE, built HERE: audit/bridge/frontend/c4.sh and c5.sh --table in J/root (git archive of HEAD's audit/)
#     over a cp -a of the C0 outputs (build/frontend/{asm,c,include,wrap}) and the bridge copy;
#   the Box: the Box run's rocq/BoxImport.vo when the Box run compiled the one module, else the chain
#     CertBox.S000..S<last> when seg64.py's run passed every file with nothing admitted; then
#     CertBox.BoxImport is a file of this job: `Require Export CertBox.S<last>.` and one Abbreviation per
#     CertBox.BoxImport.<name> that the row's ReleaseBox file uses (a name for the chain's own constant:
#     no definition, no axiom; the kernel term and Print Assumptions name the chain's constants).  Each
#     of those names must be declared by the chain or the step: params/chain_names.py reads it from
#     their Lean Import lines before any compile (dry run included).
# Exit 0: check-c4link.sh (or check-t4.sh) exit 0 with the row's Box line; 1: a failed check; 2: a
# setup error; 3: not tried (an input missing, named on the last "boxc:" lines).
set -u
here=$(cd "$(dirname "$0")" && pwd)
WT=${BOXC_WT:-$(cd "$here/../../../.." && pwd)}
J=${BOXC_J:-$WT/build/boxc}
C=${BOXC_CDIR:?set BOXC_CDIR to the compose directory of the compose log BOXC_CL}
CL=${BOXC_CL:?set BOXC_CL to the compose log to compare with}
CN=$(basename "$CL" .log); CN=${CN##*-}
BB=${BOXC_BB:-}
BL=${BOXC_BL:-}
SB=${BOXC_BRIDGE:-}
ROW=${BOXC_ROW:-Certify1_tone}
SET=${BOXC_SET:-certify}
DRY=${BOXC_DRY:-0}
STAGE=${BOXC_STAGE:-row}
FE=${BOXC_FE:-}
C0=${BOXC_C0:-compose}
P=$WT/audit/bridge/certify/params
export LEAN_IMPORT=${LEAN_IMPORT:?set LEAN_IMPORT to the patched rocq-lean-import tree} OCAMLPATH=${OCAMLPATH:?set OCAMLPATH to the findlib directory that holds yojson} COMPCERT_TREE=${COMPCERT_TREE:?set COMPCERT_TREE to a CompCert 3.18 tree with its .vo files built}
tree=$COMPCERT_TREE
T0=$(date +%s)
cd "$WT" || exit 2
missing=''
# need WHAT: a missing input; the dry run lists it and goes on, the job stops (not tried, exit 3)
need() { if [ "$DRY" = 1 ]; then echo "boxc: dry: MISSING $1"; missing="$missing; $1"; else echo "boxc: $1: not tried"; exit 3; fi; }
dryok() { [ "$DRY" = 1 ] && echo "boxc: dry: ok $1"; return 0; }
case $STAGE in row) ;; fe) [ "$SET" = certify ] || { echo "boxc: BOXC_STAGE=fe is for the certify set"; exit 2; } ;;
  *) echo "boxc: BOXC_STAGE=$STAGE: neither row nor fe"; exit 2 ;; esac
case $C0 in compose) ;; job) [ "$SET" = certify ] || { echo "boxc: BOXC_C0=job is for the certify set"; exit 2; } ;;
  *) echo "boxc: BOXC_C0=$C0: neither compose nor job"; exit 2 ;; esac
[ -z "$FE" ] || [ -s "$FE/fe.txt" ] || { echo "boxc: BOXC_FE=$FE has no fe.txt (an fe stage that ended ok)"; exit 2; }
[ -z "$FE" ] || [ "$(cd "$FE" && pwd -P)" != "$(mkdir -p "$J" && cd "$J" && pwd -P)" ] || { echo "boxc: BOXC_FE is the work directory BOXC_J ($J), which the job clears"; exit 2; }
case $SET in
  certify) RD=$P/release; unset ROWGEN_SET ;;
  t4|t4q1) RD=$P/$SET/release; export ROWGEN_SET=$SET ;;
  *) echo "boxc: BOXC_SET=$SET: neither certify nor a t4 set of rowgen.py (t4, t4q1)"; exit 2 ;;
esac
form=$(python3 "$P/rowgen.py" box-rows | awk -v m="$ROW" '$1 == m {print $3}')
echo "boxc: start $(date -u +%T)Z$([ "$DRY" = 1 ] && echo ', DRY RUN (no Rocq compile, no copy)')$([ "$STAGE" = fe ] && echo ', STAGE fe (ALL and C4 only: no Box import, no row)')$([ "$C0" = job ] && echo ', C0 in this job'); tree $WT at $(git rev-parse --short=9 HEAD) ($(git status --porcelain --untracked-files=no | wc -l) changed tracked files); set $SET, row $ROW (${form:-no} form)"
[ "$(git status --porcelain --untracked-files=no | wc -l)" -eq 0 ] && dryok "tree clean" || need "a clean tree ($(git status --porcelain --untracked-files=no | wc -l) changed tracked files)"
[ -n "$form" ] && [ "$form" != none ] && [ -s "$RD/ReleaseBox_$ROW.v" ] && dryok "$RD/ReleaseBox_$ROW.v ($form form)" ||
  { echo "boxc: no ReleaseBox_$ROW.v in $RD (box-rows: ${form:-not a row})"; exit 2; }
tag=$(sed -n 's/^Theorem \([A-Za-z0-9_]*\)_release (W : Archi.win64 = false) :$/\1/p' "$RD/ReleaseBox_$ROW.v")
[ -n "$tag" ] || { echo "boxc: ReleaseBox_$ROW.v states no <tag>_release (W : Archi.win64 = false)"; exit 2; }
grep -q "ReleaseRow_$ROW\.${tag}_release_checked" "$RD/ReleaseBox_$ROW.v" && dryok "${tag}_release is ReleaseRow_$ROW.${tag}_release_checked's instance (ReleaseAt's release_checked at the row)" ||
  { echo "boxc: ReleaseBox_$ROW.v's proof does not apply ReleaseRow_$ROW.${tag}_release_checked"; exit 2; }
# the generator's text (no Rocq): release-check and regen-check, as check-c4link.sh runs them
if python3 "$P/rowgen.py" release-check > "$WT/build/boxc-release-check.txt" 2>&1 &&
   python3 "$P/rowgen.py" regen-check --work "$WT/build/boxc-regen" > "$WT/build/boxc-regen-check.txt" 2>&1; then
  dryok "rowgen.py release-check and regen-check (set $SET): $(tail -1 "$WT/build/boxc-regen-check.txt" | cut -c1-80)"
else tail -3 "$WT/build/boxc-release-check.txt" "$WT/build/boxc-regen-check.txt"; echo "boxc: FAILED rowgen.py release-check or regen-check"; exit 1; fi
rm -rf "$WT/build/boxc-regen"
# the names the row's file takes from CertBox.BoxImport
names=$(grep -oh 'CertBox\.BoxImport\.[A-Za-z0-9_]*' "$RD/ReleaseBox_$ROW.v" | sort -u | sed 's/^CertBox\.BoxImport\.//')
# the Box run's import
[ -n "$BB" ] && [ -d "$BB" ] || need "BOXC_BB, the Box run's directory (${BB:-unset})"
STEP=${BOXC_STEP:-$BB/c4/ImportStep.vo}
last='' bform=''
if [ "$STAGE" = fe ]; then
  bform=none; echo "boxc: STAGE fe: the Box run's import, its axioms and the names not checked (the row job checks them); the step $STEP only"
elif [ -n "$BB" ] && [ -s "$BB/rocq/BoxImport.vo" ]; then
  bform=single; last=BoxImport; dryok "the Box run's import $BB/rocq/BoxImport.vo"
else
  bform=chain
  SEGEND=${BOXC_SEGEND:-'^[a-z0-9]*-seg: end .*, seg64 exit 0$'}
  if [ -n "$BL" ] && [ -s "$BL" ] && grep -q '^run end .* 0 files not reached, last passed CertBox\.S[0-9]*; admitted: none;' "$BL" && grep -q "$SEGEND" "$BL"; then
    last=$(sed -n 's/^run end .* 0 files not reached, last passed CertBox\.\(S[0-9]*\); admitted: none;.*/\1/p' "$BL" | tail -1)
    # a chain that reuses a passed prefix S000..S<k0-1> (every Box chain) lists only its own
    # files, S<k0>.., in plan.json: k0 is plan.json's "k0" (bx, h5), else BOXC_K0, else 0
    read -r nplan k0 < <(python3 -c 'import json,sys; p=json.load(open(sys.argv[1])); print(len(p["files"]), int(p.get("k0", sys.argv[2])))' "$BB/seg/plan.json" "${BOXC_K0:-0}" 2>/dev/null)
    if [ -n "$nplan" ] && [ -n "$k0" ] && [ "$last" = "S$(printf %03d $((k0 + nplan - 1)))" ] && [ -s "$BB/rocq/$last.vo" ]; then
      echo "boxc: Box run: $(grep '^run end ' "$BL" | tail -1 | cut -c1-300); $(grep "$SEGEND" "$BL" | tail -1); plan $nplan files from S$(printf %03d "$k0"), last CertBox.$last"
      dryok "the Box run's chain CertBox.S000..$last, every file passed, admitted: none"
    else
      need "the Box run's import: the chain of $BL ends at CertBox.$last, not at the last of the ${nplan:-?} files from S$(printf %03d "${k0:-0}") of $BB/seg/plan.json (or no $last.vo): not the whole closure"; last=''
    fi
  else
    need "the Box run's import: no ${BB:-BOXC_BB}/rocq/BoxImport.vo, and ${BL:-BOXC_BL} has no 'run end ... 0 files not reached, last passed CertBox.S<last>; admitted: none;' line with '$SEGEND' (the Box run's last line: $([ -n "$BL" ] && [ -s "$BL" ] && grep '^run end \|EXIT\|seg64 exit' "$BL" | tail -1 | cut -c1-200))"
  fi
fi
# no axiom substitution and nothing admitted in the chain's own Rocq text (the Print Assumptions of the
# row's theorem in fail mode is the check; this names a substitution before any compile)
if [ -n "$last" ] && [ "$bform" = chain ]; then
  n=${last#S}; n=$((10#$n)); bad=''
  for k in $(seq 0 "$n"); do f=$(printf 'S%03d' "$k")
    [ -s "$BB/rocq/$f.v" ] && [ -s "$BB/rocq/$f.vo" ] || { bad="$bad $f(no .v/.vo)"; continue; }
    for g in "$BB/rocq/$f.v" $(sed -n 's/^Load "\([^"]*\)"\.$/\1/p' "$BB/rocq/$f.v" | sed "s|^|$BB/rocq/|"); do
      grep -qE '^[[:space:]]*(Axiom|Axioms|Parameter|Parameters|Conjecture|Hypothesis|Variable)[[:space:]]|Admitted\.|admit\.|Unset Lean Error Mode|Lean Error Mode "(Warn|Admit|Axiom)' "$g" 2>/dev/null && bad="$bad $(basename "$g")"
    done
  done
  # every ndjson file a `Lean Import "F" a b.` of the chain reads: no {"axiom": line (seg64's fallback for a
  # failed proof is such a line)
  ax=$(cd "$BB/rocq" && for k in $(seq 0 "$n"); do f=$(printf 'S%03d.v' "$k"); echo "$f"; sed -n 's/^Load "\([^"]*\)"\.$/\1/p' "$f"; done |
    xargs cat 2>/dev/null | sed -n 's/^.*Lean Import "\([^"]*\)" .*$/\1/p' | sort -u |
    while read -r nd; do [ -s "$nd" ] || { echo "$nd(missing)"; continue; }; c=$(grep -c '^{"axiom":' "$nd"); [ "$c" -eq 0 ] || echo "$nd($c axiom lines: $(grep -n '^{"axiom":' "$nd" | cut -d: -f1 | head -5 | tr '\n' ' '))"; done)
  [ -z "$ax" ] || bad="$bad $ax"
  [ -z "$bad" ] && dryok "the chain's S000..$last.v and their Loaded files: no Axiom, Parameter, Admitted or admit, Error Mode Fail, and no {\"axiom\": line in the ndjson files they import" ||
    { echo "boxc: the chain is not axiom-free or not Fail mode:$bad"; exit 1; }
fi
# each of those names declared by the chain or the step (else the BoxImport re-export below does not
# compile): params/chain_names.py reads the Lean Import lines of the step's ImportStep.v, of
# S000..S<last> and of the files they Load, and maps each declaration's Lean name to its Rocq name as
# the plugin does.  A Box run of check_sound's closure alone declares none of the 3 names
# of ReleaseBox_Certify1_tone.v (they are of release/BoxProbe.lean's closure: the Box run's bx extension)
if [ -n "$last" ] && [ "$bform" = chain ]; then
  SD=$(dirname "$STEP")
  if [ ! -s "$SD/ImportStep.v" ]; then need "the step's ImportStep.v ($SD/ImportStep.v), for the names it declares"
  else
    # shellcheck disable=SC2086
    python3 "$P/chain_names.py" "$BB/rocq" "$last" "$SD" $names > "$WT/build/boxc-names.txt" 2>&1; rc=$?
    sed 's/^/boxc:   /' "$WT/build/boxc-names.txt" | cut -c1-300
    case $rc in
      0) dryok "the $(echo $names | wc -w) names ReleaseBox_$ROW.v takes from CertBox.BoxImport, each declared by the chain or the step" ;;
      1) need "the names ReleaseBox_$ROW.v takes from CertBox.BoxImport, each declared by the chain CertBox.S000..$last or the step (chain_names.py):$(sed -n 's/^MISSING / /p' "$WT/build/boxc-names.txt" | tr '\n' ' ')not declared" ;;
      *) echo "boxc: chain_names.py exit $rc"; exit 2 ;;
    esac
  fi
fi
# the step
if [ "$SET" = certify ]; then
  CB=$C/build/bridge/certify/compose; BRSTEP=$CB/ImportStep.vo
  for l in '^certify bridge: ok' '^helper export equality: ok' '^C0 wrappers: ok'; do
    [ "$C0" = job ] && [ "$l" = '^C0 wrappers: ok' ] &&
      { echo "boxc: BOXC_C0=job: compose/run.sh's C0 block runs in this job, in $WT over $CN's build/bridge/certify/lean: $CN's C0 line is not read"; continue; }
    if [ -s "$CL" ] && grep -q "$l" "$CL"; then echo "boxc: $CN: $(grep -m1 "$l" "$CL" | cut -c1-200)"; dryok "$CN's '$l' line"
    else need "$CN's '$l' line ($CL)"; fi
  done
  have_ab=0; grep -q '^asmbridge: ok' "$CL" 2>/dev/null && have_ab=1
  have_fe=0; grep -q '^front end at every row: ok' "$CL" 2>/dev/null && have_fe=1
  echo "boxc: $CN: asmbridge ok $have_ab ($(grep -m1 '^asmbridge: ok' "$CL" 2>/dev/null | cut -c1-120)), front end at every row ok $have_fe ($(grep -m1 '^front end at every row: ok' "$CL" 2>/dev/null | cut -c1-120)); a 0 is built here"
else
  SNAP=${BOXC_SNAP:-}
  [ -z "$SB" ] || { echo "boxc: BOXC_BRIDGE is for the certify set only (a set row's bridge is its quarter's snapshot)"; exit 2; }
  [ -n "$SNAP" ] || { echo "boxc: BOXC_SET=$SET needs BOXC_SNAP (the quarter's snapshot: pinned include c4 compose)"; exit 2; }
  for d in pinned include c4 compose; do [ -d "$SNAP/$d" ] || { echo "boxc: no $SNAP/$d"; exit 2; }; done
  BRSTEP=$SNAP/compose/ImportStep.vo
fi
# this tree is the compose's commit but for its own files (see BOXC_CL)
if [ "$SET" = certify ]; then
  cc=$(sed -n "s|^compose [^ ]* in $C at \([0-9a-f]\{7,40\}\)\$|\1|p; s|^asmbridge: repository: $C, HEAD \([0-9a-f]\{40\}\),.*|\1|p" "$CL" 2>/dev/null | head -1)
  if [ -z "$cc" ]; then need "$CN's commit (a 'compose <name> in $C at <sha>' or 'asmbridge: repository: $C, HEAD <sha>' line in $CL)"
  elif ! git cat-file -e "$cc^{commit}" 2>/dev/null; then need "$CN's commit $cc in this repository"
  else
    td=$(git diff --name-only "$cc" HEAD -- . ':(exclude)audit/bridge/certify/params' ':(exclude)audit/bridge/certify/tests' ':(exclude)*.md')
    if [ -z "$td" ]; then dryok "this tree is $CN's commit $cc but for audit/bridge/certify/params/, tests/ and *.md ($(git diff --name-only "$cc" HEAD | wc -l) files there)"
    else need "this tree at $CN's commit $cc but for audit/bridge/certify/params/, tests/ and *.md: $(echo "$td" | wc -l) other files differ ($(echo "$td" | head -3 | tr '\n' ' ')...)"; fi
  fi
fi
cs=$(date -u -d "${BOXC_CSTART:-2026-11-16T04:18:22Z}" +%s)
# the compose's end, its log's last "HH:MM:SSZ EXIT n" line, on CSTART's day or the next: an output
# newer than that is a later compose's (each compose rewrites the directory)
ce=''
if [ "$SET" = certify ] && [ -s "$CL" ]; then
  e=$(grep -E '^[0-9]{2}:[0-9]{2}:[0-9]{2}Z EXIT [0-9]+$' "$CL" | tail -1 | cut -c1-8)
  if [ -n "$e" ]; then ce=$(date -u -d "$(date -u -d "@$cs" +%F)T${e}Z" +%s); [ "$ce" -ge "$cs" ] || ce=$((ce + 86400)); fi
fi
# fresh F: F (a file, or every file of a directory) is the compose's: newer than its start, not newer
# than its end
fresh() { local o
  if [ -d "$1" ]; then
    [ -n "$(find "$1" -type f -print -quit)" ] || { echo "boxc: $1 has no files: not $CN's output"; exit 2; }
    o=$(find "$1" -type f ! -newermt "@$cs" | head -3 | tr '\n' ' ')
    [ -z "$o" ] || { echo "boxc: $1 has files older than $CN's start ($o...): not $CN's output"; exit 2; }
    if [ -n "$ce" ]; then o=$(find "$1" -type f -newermt "@$((ce + 1))" | head -3 | tr '\n' ' ')
      [ -z "$o" ] || { echo "boxc: $1 has files newer than $CN's end ($o...): a later compose's output, not $CN's"; exit 2; }; fi
    return 0
  fi
  [ -s "$1" ] && [ "$(stat -c %Y "$1")" -gt "$cs" ] || { echo "boxc: $1 missing or older than $CN's start: not $CN's output"; exit 2; }
  [ -z "$ce" ] || [ "$(stat -c %Y "$1")" -le "$ce" ] || { echo "boxc: $1 is newer than $CN's end: a later compose's output, not $CN's"; exit 2; }; }
# bridge_same SAVED CUR: every source file of the saved bridge is the compose's (see BOXC_BRIDGE)
bridge_same() { local a=$1 b=$2 la lb va vb f d=0
  la=$(cd "$a" && find . -type f ! -name '*.vo' ! -name '*.vos' ! -name '*.vok' ! -name '*.glob' ! -name '*.aux' ! -path './log/*' | sort)
  lb=$(cd "$b" && find . -type f ! -name '*.vo' ! -name '*.vos' ! -name '*.vok' ! -name '*.glob' ! -name '*.aux' ! -path './log/*' | sort)
  va=$(cd "$a" && find . -type f -name '*.vo' | sort); vb=$(cd "$b" && find . -type f -name '*.vo' | sort)
  if [ "$la" != "$lb" ] || [ "$va" != "$vb" ]; then
    local fa fb; fa=$(printf '%s\n%s\n' "$la" "$va" | LC_ALL=C sort); fb=$(printf '%s\n%s\n' "$lb" "$vb" | LC_ALL=C sort)
    echo "boxc:   the file lists differ: only in the saved bridge: $(LC_ALL=C comm -23 <(echo "$fa") <(echo "$fb") | grep -c .) ($(LC_ALL=C comm -23 <(echo "$fa") <(echo "$fb") | head -5 | tr '\n' ' ')); only in $CN's: $(LC_ALL=C comm -13 <(echo "$fa") <(echo "$fb") | grep -c .) ($(LC_ALL=C comm -13 <(echo "$fa") <(echo "$fb") | head -5 | tr '\n' ' '))"; return 1; fi
  for f in $la; do
    if [ "$f" = ./out/bind-digests.txt ]; then
      cmp -s <(awk '{print $1, $(NF-4), $(NF-3), $NF}' "$a/$f") <(awk '{print $1, $(NF-4), $(NF-3), $NF}' "$b/$f") ||
        { echo "boxc:   $f: the statement-closure digests differ"; d=$((d+1)); }
    else cmp -s "$a/$f" "$b/$f" || { [ $d -lt 5 ] && echo "boxc:   $f differs"; d=$((d+1)); }; fi
  done
  echo "boxc:   $(echo "$la" | wc -l) source files compared ($(echo "$va" | wc -l) .vo in each), $d differ"
  [ $d -eq 0 ]; }
# BOXC_C0=job: the certify block's bridge modules (EmitRows.lean's input), the compose's, and this tree's
# Lean build up to date (C0 emits the C of the tree's library)
if [ "$C0" = job ]; then
  CLD=$C/build/bridge/certify/lean
  if [ ! -d "$CLD/BridgeCertify" ] || [ -z "$(find "$CLD" -type f -print -quit)" ]; then need "$CN's build/bridge/certify/lean ($CLD/BridgeCertify), the certify block's bridge modules"
  elif [ -n "$(find "$CLD" -type f ! -newermt "@$cs" -print -quit)" ]; then need "$CN's build/bridge/certify/lean: $CLD has files older than $CN's start ($(find "$CLD" -type f ! -newermt "@$cs" | head -2 | tr '\n' ' '))"
  elif [ -n "$ce" ] && [ -n "$(find "$CLD" -type f -newermt "@$((ce + 1))" -print -quit)" ]; then need "$CN's build/bridge/certify/lean: $CLD has files newer than $CN's end"
  else dryok "$CN's build/bridge/certify/lean ($(find "$CLD" -type f | wc -l) files, each newer than $CN's start)"; fi
  if (lake build --no-build && lake build --no-build LeanCodegenCertify.Bridge) > "$WT/build/boxc-nobuild.txt" 2>&1; then dryok "this tree's Lean build is up to date ($(grep -c 'up-to-date' "$WT/build/boxc-nobuild.txt") lake build --no-build targets: $(grep 'up-to-date' "$WT/build/boxc-nobuild.txt" | tr '\n' ' '))"
  else tail -3 "$WT/build/boxc-nobuild.txt"; need "this tree's Lean build up to date (lake build --no-build, and LeanCodegenCertify.Bridge for EmitRows.lean)"; fi
fi
s0=''
if [ "$SET" = certify ] && [ ! -s "$BRSTEP" ]; then need "$CN's bridge ($BRSTEP)"
elif [ "$SET" = certify ] && [ "$(stat -c %Y "$BRSTEP")" -le "$cs" ]; then need "$CN's ImportStep.vo ($BRSTEP is older than $CN's start ${BOXC_CSTART:-2026-11-16T04:18:22Z})"
elif [ "$SET" = certify ] && [ -n "$ce" ] && [ "$(stat -c %Y "$BRSTEP")" -gt "$ce" ]; then need "$CN's ImportStep.vo ($BRSTEP, $(date -u -d "@$(stat -c %Y "$BRSTEP")" +%T)Z, is newer than $CN's end $(date -u -d "@$ce" +%T)Z: a later compose's output)"
elif [ "$SET" = certify ] && [ -n "$SB" ]; then
  s0=$(md5sum < "$BRSTEP" | cut -c1-12)
  if [ ! -s "$SB/ImportStep.vo" ]; then need "the saved bridge BOXC_BRIDGE=$SB (no ImportStep.vo)"
  else
    echo "boxc: the saved bridge $SB (ImportStep.vo $(md5sum < "$SB/ImportStep.vo" | cut -c1-12) of $(date -u -d "@$(stat -c %Y "$SB/ImportStep.vo")" +%FT%TZ)) against $CN's $CB (ImportStep.vo $s0):"
    if bridge_same "$SB" "$CB"; then dryok "the saved bridge's sources are $CN's, byte for byte"; BRSTEP=$SB/ImportStep.vo
    else need "a saved bridge with $CN's sources: $SB's differ from $CB's"; fi
  fi
fi
s1=$( [ -s "$BRSTEP" ] && md5sum < "$BRSTEP" | cut -c1-12); s2=$( [ -s "$STEP" ] && md5sum < "$STEP" | cut -c1-12)
if [ -z "$s1" ]; then need "the bridge's ImportStep.vo ($BRSTEP)"
elif [ -z "$s2" ]; then need "the Box run's step ($STEP)"
elif [ "$s1" != "$s2" ]; then need "an import over the bridge's step: the bridge's ImportStep.vo $s1 ($BRSTEP) is not the Box run's step $s2 ($STEP), so the Box run's import does not load over it$([ -z "$SB" ] && [ "$SET" = certify ] && echo " (BOXC_BRIDGE: a saved bridge over the Box run's step)")"
else dryok "the bridge's ImportStep.vo $s1 ($BRSTEP) = the Box run's step $s2"; fi
[ -n "$SB" ] && [ "$SET" = certify ] && have_fe=0 && echo "boxc: BOXC_BRIDGE: C4 is built here over the saved bridge ($CN's c4 is compiled over its own step $s0); $([ "$C0" = job ] && echo "ALL too, over this job's C0" || echo "ALL from $CN when it has 'asmbridge: ok' (ALL requires no Bridge module)")"
if [ "$DRY" = 1 ]; then
  if [ -z "$missing" ]; then echo "boxc: dry: ready, $(( $(date +%s) - T0 )) s: every input there (queue the job)"; exit 0; fi
  echo "boxc: dry: not ready, $(( $(date +%s) - T0 )) s; missing:${missing#;}"; exit 3
fi
# manifest: the inputs of ALL and C4 (the fe stage writes it, the row job compares it)
manifest() { echo "audit $(git rev-parse HEAD:audit)"; echo "LEAN_IMPORT $LEAN_IMPORT"; echo "COMPCERT_TREE $tree"
  echo "rocq $(rocq --version 2>&1 | tr '\n' ' ')"
  (cd "$J/bridge" && find . -type f ! -path './log/*' | sort | xargs md5sum | sed 's/^/bridge /')
  if [ "$C0" = job ]; then
    # C0's inputs: the whole tree (the library C0 emits), the Lean toolchain, the three ccomp, the certify
    # block's bridge modules and the helper exports
    echo "tree $(git rev-parse 'HEAD^{tree}')"; echo "lean $(lean --version 2>&1 | tr '\n' ' ')"
    for t in "${CCOMP:?set CCOMP to the ccomp binary of an installed CompCert 3.18}" "${CCOMP_CERT:?set CCOMP_CERT to the ccomp-cert binary of the certified CompCert 3.18 tree}" "$(command -v "${CCOMP:-ccomp}")"; do
      echo "ccomp $t $(md5sum < "$t" | cut -c1-32)"; done
    (cd "$J/certify-lean" && find . -type f | sort | xargs md5sum | sed 's/^/certify-lean /')
    (cd "$J/helper-exports" && find . -type f | sort | xargs md5sum | sed 's/^/helper-exports /')
  else
    (cd "$BR/build" && find frontend/asm frontend/c frontend/include frontend/wrap helper-exports -type f | sort | xargs md5sum | sed 's/^/c0 /')
  fi; }
# run_c0: compose/run.sh's C0 block (diff-asm.sh, wrap-run.sh, tests/wrap-run-duplicate.sh)
# in this tree, over the copy of the compose's build/bridge/certify/lean (BOXC_C0=job)
run_c0() { local s rc dup
  rm -rf "$WT/build/frontend" "$WT/build/bridge/certify/lean"; mkdir -p "$WT/build/frontend" "$WT/build/bridge/certify" || return 1
  cp -a "$J/certify-lean" "$WT/build/bridge/certify/lean" || return 1
  s=$(date +%s)
  (cd "$WT" && /usr/bin/time -f TIME_%e_s_MAXRSS_%M_KB sh audit/bridge/frontend/diff-asm.sh > build/frontend/c0-diff-asm.log 2>&1) ||
    { tail -20 "$WT/build/frontend/c0-diff-asm.log"; echo "boxc: C0: diff-asm.sh FAILED ($WT/build/frontend/c0-diff-asm.log)"; return 1; }
  rc=0; (cd "$WT" && /usr/bin/time -f TIME_%e_s_MAXRSS_%M_KB sh audit/bridge/frontend/wrap-run.sh > build/frontend/c0-wrap-run.log 2>&1) || rc=$?
  [ $rc -eq 0 ] || { tail -20 "$WT/build/frontend/c0-wrap-run.log"; echo "boxc: C0: wrap-run.sh FAILED, exit $rc ($WT/build/frontend/c0-wrap-run.log)"; return 1; }
  dup=$(cd "$WT" && sh audit/bridge/frontend/tests/wrap-run-duplicate.sh 2>&1) || { echo "$dup" | tail -5; echo "boxc: C0: tests/wrap-run-duplicate.sh FAILED"; return 1; }
  echo "boxc: C0 (compose/run.sh's C0 block in $WT over $CN's build/bridge/certify/lean): ok, diff-asm.sh ($(grep -v '^TIME_' "$WT/build/frontend/c0-diff-asm.log" | tail -1); $(grep '^TIME_' "$WT/build/frontend/c0-diff-asm.log" | tail -1)) and wrap-run.sh ($(grep '^# wrap-run:' "$WT/build/frontend/c0-wrap-run.log" | sed 's/^# //'); $(grep '^TIME_' "$WT/build/frontend/c0-wrap-run.log" | tail -1)), $(echo "$dup" | tail -n 1 | cut -c1-120), in $(( $(date +%s) - s )) s"; }
# he_kept: every file of the fe stage's copy $1 of the helper exports is still the compose's $2, byte for
# byte, and none that the compose added since is a .c, .s or Export*.v (check-asmbridge.sh's inputs)
he_kept() { local f n=0 a
  while IFS= read -r f; do
    cmp -s "$1/$f" "$2/$f" || { echo "boxc: helper-exports: $f of the fe stage's copy is not $CN's: copied from $CN"; return 1; }
    n=$((n+1)); done < <(cd "$1" && find . -type f | LC_ALL=C sort)
  a=$(LC_ALL=C comm -13 <(cd "$1" && find . -type f | LC_ALL=C sort) <(cd "$2" && find . -type f | LC_ALL=C sort))
  if echo "$a" | grep -qE '\.c$|\.s$|/Export[^/]*\.v$'; then
    echo "boxc: helper-exports: $CN added $(echo "$a" | grep -E '\.c$|\.s$|/Export[^/]*\.v$' | head -3 | tr '\n' ' ')since the fe stage's copy: copied from $CN"; return 1; fi
  echo "boxc: helper-exports: the fe stage's copy, $n files, each $CN's byte for byte; $CN added $(echo "$a" | grep -c .) since (no .c, .s or Export*.v: $(echo "$a" | head -3 | tr '\n' ' ')...)"; }
# fe_reuse: the fe stage's ALL and C4 when its manifest is this job's.  A hit (reuse=1) goes straight
# to the copies of the fe stage's ALL and C4: every branch below that builds the root BR, runs C0,
# copies the compose's C0 outputs or builds ALL or C4 is guarded by reuse=0 (with
# BOXC_C0=job a hit skipped the root, and the unguarded copy branch then expanded the unset BR under
# set -u and stopped the job before the copies; tests/check_boxc_reuse.sh is the regression).  BR is
# empty until the root is made, and need_root refuses a build branch without it.
reuse=0 BR=''
need_root() { [ -n "$BR" ] && [ -d "$BR" ] || { echo "boxc: $1 needs the root (J/root), which this job did not make (reuse $reuse)"; exit 2; }; }
fe_reuse() { [ -n "$FE" ] || return 0
  if cmp -s "$J/fe-inputs.txt" "$FE/fe.txt" && [ -s "$FE/ab/AsmBridge.vo" ] && [ -s "$FE/c4/FrontendEntry.vo" ]; then
    reuse=1; echo "boxc: BOXC_FE=$FE: the same inputs (manifest md5 $(md5sum < "$FE/fe.txt" | cut -c1-12)): ALL and C4 are its copies"
  else echo "boxc: BOXC_FE=$FE: other inputs ($(diff "$FE/fe.txt" "$J/fe-inputs.txt" 2>&1 | grep -c '^[<>]') manifest lines differ: $(diff "$FE/fe.txt" "$J/fe-inputs.txt" 2>&1 | grep '^[<>]' | head -3 | tr '\n' ' ')): ALL and C4 built here"; fi; }
rm -rf "$J"; mkdir -p "$J/box" || exit 2
if [ "$SET" = certify ]; then
  cp -a "${SB:-$CB}" "$J/bridge" || { echo "boxc: copy of the bridge failed"; exit 2; }
  if [ -n "$SB" ]; then bridge_same "$J/bridge" "$CB" || { echo "boxc: the saved bridge's copy is not $CN's sources"; exit 2; }
  else fresh "$J/bridge"; fi
  [ "$(md5sum < "$J/bridge/ImportStep.vo" | cut -c1-12)" = "$s2" ] || { echo "boxc: the bridge copy's ImportStep.vo is not the Box run's step $s2"; exit 2; }
  BRIDGE=$J/bridge
else BRIDGE=$SNAP/compose; fi
[ "$STAGE" = fe ] && [ "$SET" = certify ] && have_fe=0
[ -n "$FE" ] && [ "$SET" = certify ] && have_fe=0
[ "$C0" = job ] && have_ab=0
if [ "$C0" = job ]; then
  cp -a "$CLD" "$J/certify-lean" || { echo "boxc: copy of $CLD failed"; exit 2; }
  if [ -n "$FE" ] && [ -d "$FE/helper-exports" ] && he_kept "$FE/helper-exports" "$C/build/helper-exports"; then
    cp -a "$FE/helper-exports" "$J/helper-exports" || { echo "boxc: copy of $FE/helper-exports failed"; exit 2; }
  else cp -a "$C/build/helper-exports" "$J/helper-exports" || { echo "boxc: copy of build/helper-exports failed"; exit 2; }; fi
  fresh "$J/certify-lean"; fresh "$J/helper-exports"
  manifest > "$J/fe-inputs.txt" || { echo "boxc: the manifest failed"; exit 2; }
  echo "boxc: the inputs of C0, ALL and C4: $(wc -l < "$J/fe-inputs.txt") lines, md5 $(md5sum < "$J/fe-inputs.txt" | cut -c1-12) ($J/fe-inputs.txt)"
  fe_reuse
fi
if [ "$SET" = certify ] && [ $reuse = 0 ] && { [ $have_fe = 0 ] || [ $have_ab = 0 ]; }; then
  BR=$J/root; rm -rf "$BR"; mkdir -p "$BR/build/bridge/certify" "$BR/build/frontend" || exit 2
  git archive HEAD audit | tar -x -C "$BR" || { echo "boxc: git archive failed"; exit 2; }
  cp -a "$J/bridge" "$BR/build/bridge/certify/compose" || exit 2
fi
if [ "$SET" = certify ] && [ $reuse = 0 ] && [ "$C0" = job ]; then
  need_root "C0"
  run_c0 || { echo "boxc: FAILED at C0"; exit 1; }
  for d in asm c include wrap; do cp -a "$WT/build/frontend/$d" "$BR/build/frontend/" || { echo "boxc: copy of this job's build/frontend/$d failed"; exit 2; }; done
  cp -a "$J/helper-exports" "$BR/build/helper-exports" || exit 2
  [ -s "$BR/build/frontend/c/certify-runs.txt" ] || { echo "boxc: no build/frontend/c/certify-runs.txt in this job's C0 outputs"; exit 2; }
  echo "boxc: root $BR: git archive $(git rev-parse --short=9 HEAD) audit/, this job's C0 outputs (asm c include wrap: $(du -sh "$BR/build/frontend" | cut -f1); certify-runs.txt $(wc -l < "$BR/build/frontend/c/certify-runs.txt") lines) and $CN's helper-exports at $(date -u +%T)Z"
elif [ "$SET" = certify ] && [ $reuse = 0 ] && { [ $have_fe = 0 ] || [ $have_ab = 0 ]; }; then
  need_root "the copy of $CN's C0 outputs"
  for d in asm c include wrap; do cp -a "$C/build/frontend/$d" "$BR/build/frontend/" || { echo "boxc: copy of build/frontend/$d failed"; exit 2; }; done
  cp -a "$C/build/helper-exports" "$BR/build/helper-exports" || { echo "boxc: copy of build/helper-exports failed"; exit 2; }
  for d in asm c include wrap; do fresh "$BR/build/frontend/$d"; done; fresh "$BR/build/helper-exports"
  [ -s "$BR/build/frontend/c/certify-runs.txt" ] || { echo "boxc: no build/frontend/c/certify-runs.txt in $CN's C0 outputs"; exit 2; }
  echo "boxc: root $BR: git archive $(git rev-parse --short=9 HEAD) audit/, C0 outputs (asm c include wrap: $(du -sh "$BR/build/frontend" | cut -f1); certify-runs.txt $(wc -l < "$BR/build/frontend/c/certify-runs.txt") lines) and helper-exports copied from $C at $(date -u +%T)Z"
  manifest > "$J/fe-inputs.txt" || { echo "boxc: the manifest failed"; exit 2; }
  echo "boxc: the inputs of ALL and C4: $(wc -l < "$J/fe-inputs.txt") lines, md5 $(md5sum < "$J/fe-inputs.txt" | cut -c1-12) ($J/fe-inputs.txt)"
fi
[ "$C0" = compose ] && [ "$SET" = certify ] && [ $reuse = 0 ] && fe_reuse
if [ "$SET" = certify ]; then
  if [ $reuse = 1 ]; then
    cp -a "$FE/ab" "$J/ab" && cp -a "$FE/c4" "$J/c4" || { echo "boxc: copy of the fe stage's ALL and C4 failed"; exit 2; }
  elif [ $reuse = 0 ] && [ $have_ab = 1 ]; then
    cp -a "$C/build/bridge/certify/asmbridge-gate/all" "$J/ab" || { echo "boxc: copy of ALL failed"; exit 2; }
    fresh "$J/ab"
  else
    need_root "check-asmbridge.sh (ALL)"
    s=$(date +%s)
    (cd "$BR" && HELPER_EXPORTS="$BR/build/helper-exports" JOBS=4 /usr/bin/time -f TIME_%e_s_MAXRSS_%M_KB bash audit/bridge/certify/params/check-asmbridge.sh "$tree" "$BR/build/bridge/certify/asmbridge-gate" \
      "$BR/build/frontend/asm/pinned" "$BR/build/frontend/include" > "$J/asmbridge.log" 2>&1); rc=$?
    grep '^asmbridge: ok\|^asmbridge: FAIL\|^TIME_' "$J/asmbridge.log" | cut -c1-300
    echo "boxc: check-asmbridge.sh EXIT $rc, $(( $(date +%s) - s )) s"
    [ $rc -eq 0 ] || { tail -20 "$J/asmbridge.log"; echo "boxc: FAILED at check-asmbridge.sh"; exit 1; }
    cp -a "$BR/build/bridge/certify/asmbridge-gate/all" "$J/ab" || exit 2
  fi
  [ -s "$J/ab/AsmBridge.vo" ] || { echo "boxc: no AsmBridge.vo in ALL"; exit 2; }
  if [ $reuse = 1 ]; then :
  elif [ $reuse = 0 ] && [ $have_fe = 1 ]; then
    cp -a "$C/build/frontend/c4" "$J/c4" || { echo "boxc: copy of c4 failed"; exit 2; }
    fresh "$J/c4"
  else
    need_root "c4.sh and c5.sh --table (C4)"
    s=$(date +%s); rc=0
    (cd "$BR" && BRIDGE_BUILD=build/bridge/certify/compose C5_JOBS=4 /usr/bin/time -f TIME_%e_s_MAXRSS_%M_KB sh audit/bridge/frontend/c4.sh > "$J/c4-gate.log" 2>&1) || rc=$?
    grep '^# c4:\|^certify rows: \|^TIME_' "$J/c4-gate.log" | cut -c1-300
    echo "boxc: c4.sh EXIT $rc, $(( $(date +%s) - s )) s"
    [ $rc -eq 0 ] || { tail -20 "$J/c4-gate.log"; echo "boxc: FAILED at c4.sh"; exit 1; }
    s=$(date +%s)
    (cd "$BR" && BRIDGE_BUILD=build/bridge/certify/compose C5_JOBS=4 /usr/bin/time -f TIME_%e_s_MAXRSS_%M_KB sh audit/bridge/frontend/c5.sh --table > "$J/c5-table.log" 2>&1) || rc=$?
    grep '^c5 table: certify row\|^c5 table: ok\|^c5 table: FAIL\|^TIME_' "$J/c5-table.log" | cut -c1-300
    echo "boxc: c5.sh --table EXIT $rc, $(( $(date +%s) - s )) s"
    [ $rc -eq 0 ] || { tail -20 "$J/c5-table.log"; echo "boxc: FAILED at c5.sh --table"; exit 1; }
    cp -a "$BR/build/frontend/c4" "$J/c4" || exit 2
  fi
  [ -s "$J/c4/FrontendEntry.vo" ] || { echo "boxc: no FrontendEntry.vo in C4"; exit 2; }
fi
if [ "$STAGE" = fe ]; then
  cp "$J/fe-inputs.txt" "$J/fe.txt" || exit 2
  echo "boxc: fe: ok, ALL ($(ls "$J/ab"/*.vo | wc -l) .vo, $(du -sh "$J/ab" | cut -f1)) and C4 ($(ls "$J/c4"/*.vo | wc -l) .vo, $(du -sh "$J/c4" | cut -f1)) over the bridge $(md5sum < "$J/bridge/ImportStep.vo" | cut -c1-12) (the Box run's step), manifest $J/fe.txt md5 $(md5sum < "$J/fe.txt" | cut -c1-12)"
  echo "boxc: end $(date -u +%T)Z, $(( $(date +%s) - T0 )) s in all, STAGE fe, exit 0"; exit 0
fi
if [ $bform = single ]; then
  cp -a "$BB/rocq/BoxImport.vo" "$J/box/" || exit 2
  for f in "$BB"/rocq/S[0-9]*.vo; do [ -e "$f" ] && cp -a "$f" "$J/box/"; done
else
  n=${last#S}; n=$((10#$n))
  for k in $(seq 0 "$n"); do f=$(printf 'S%03d' "$k"); cp -a "$BB/rocq/$f.v" "$BB/rocq/$f.vo" "$J/box/" || exit 2; done
  { echo "(* boxc.sh: CertBox.BoxImport as the Box run's chain CertBox.S000..$last (seg64.py, Error Mode Fail, every file passed,"
    echo "   nothing admitted), re-exported, with the names the ReleaseBox file uses as Abbreviations of the chain's own"
    echo "   constants: no definition, no axiom. *)"
    echo "Require Export CertBox.$last."
    for x in $names; do echo "Abbreviation $x := $x."; done; } > "$J/box/BoxImport.v"
  (cd "$J/box" && /usr/bin/time -f TIME_%e_s_MAXRSS_%M_KB rocq compile -q -Q "$LEAN_IMPORT/src" LeanImport -I "$LEAN_IMPORT/src" -R "$BRIDGE" Bridge -R . CertBox BoxImport.v > BoxImport.log 2>&1) ||
    { tail -20 "$J/box/BoxImport.log"; echo "boxc: FAILED the BoxImport re-export"; exit 1; }
  echo "boxc: CertBox.BoxImport = Require Export CertBox.$last + $(echo $names | wc -w) Abbreviations ($(echo $names | tr '\n' ' ')): $(tail -1 "$J/box/BoxImport.log")"
fi
s=$(date +%s)
if [ "$SET" = certify ]; then
  echo "boxc: copies at $(date -u +%T)Z: bridge $(ls "$J/bridge"/*.vo | wc -l) .vo (ImportStep.vo $s1 = the Box run's $s2), ab $(du -sh "$J/ab" | cut -f1) ($(ls "$J/ab"/*.vo | wc -l) .vo), c4 $(du -sh "$J/c4" | cut -f1) ($(ls "$J/c4"/*.vo | wc -l) .vo), box $bform $(du -sh "$J/box" | cut -f1) ($(ls "$J/box"/*.vo | wc -l) .vo)"
  C4_BRIDGE=$J/bridge C4_BOX=$J/box C4_BOX_ROWS=$ROW C4_BOX_JOBS=1 CTIME=${BOXC_CTIME:-900} /usr/bin/time -f TIME_%e_s_MAXRSS_%M_KB \
    bash "$P/check-c4link.sh" "$tree" "$J/ab" "$J/c4" "$J/c4link" > "$J/c4link.log" 2>&1
  rc=$?; K=$J/c4link; AB=$J/ab C4=$J/c4
else
  C4_BOX=$J/box C4_BOX_ROWS=$ROW C4_BOX_JOBS=1 CTIME=${BOXC_CTIME:-900} /usr/bin/time -f TIME_%e_s_MAXRSS_%M_KB \
    bash "$P/check-t4.sh" "$tree" "$J/t4" "$SNAP" all > "$J/c4link.log" 2>&1
  rc=$?; K=$J/t4/c4link; AB=$J/t4/ab/all C4=$SNAP/c4
fi
grep '^c4link: ok row .*_release_checked\|^c4link: ok row .*_release, no Box\|^c4link: FAIL\|^c4link: Box \|^c4link: ok, \|^c4link: FAILED\|^c4link: rowgen\|^check-t4: \(ok\|FAIL\)\|^TIME_' "$J/c4link.log" | cut -c1-600
echo "boxc: check-c4link exit $rc, $(( $(date +%s) - s )) s"
if [ -s "$K/ReleaseBox_$ROW.vo" ]; then
  inc="-Q $LEAN_IMPORT/src LeanImport -I $LEAN_IMPORT/src -R $tree/flocq Flocq -R $tree/MenhirLib MenhirLib"
  for d in lib common x86_64 x86 backend cfrontend driver cparser export; do inc="$inc -R $tree/$d compcert.$d"; done
  inc="$inc -R $BRIDGE Bridge -R $AB LeanCodegenParams -R $C4 Frontend -R $K CertLink -R $J/box CertBox"
  { echo "Require CertLink.ReleaseBox_$ROW."
    for x in $names; do case $x in *_certificate) ;; *) echo "Check CertBox.BoxImport.$x."; echo "Locate CertBox.BoxImport.$x." ;; esac; done
    echo "Check CertLink.ReleaseBox_$ROW.${tag}_checked."
    echo "Print Assumptions CertLink.ReleaseBox_$ROW.${tag}_checked."
    echo "Check CertLink.ReleaseBox_$ROW.${tag}_release."; } > "$K/Ans_$ROW.v"
  # shellcheck disable=SC2086
  (cd "$K" && timeout 600 rocq compile -q $inc "Ans_$ROW.v" > "Ans_$ROW.log" 2>&1); arc=$?
  echo "boxc: Ans_$ROW.v exit $arc (the imported names, their types and modules, the row's answer: ${tag}_checked's statement and Print Assumptions):"
  sed 's/^/boxc:   /' "$K/Ans_$ROW.log" | cut -c1-400 | head -80
  [ -s "$K/assumptions-box-$ROW.txt" ] && { echo "boxc: check_assumptions.py (fail mode, trusted-compiled.txt) on ${tag}_release:"; sed 's/^/boxc:   /' "$K/assumptions-box-$ROW.txt" | head -20; }
  echo "boxc: ReleaseBox_$ROW.v's Print Assumptions:"; sed -n '/^Axioms:\|^Closed under/,$p' "$K/ReleaseBox_$ROW.log" | sed 's/^/boxc:   /' | head -40
fi
echo "boxc: end $(date -u +%T)Z, $(( $(date +%s) - T0 )) s in all, check-c4link exit $rc"
exit $rc
