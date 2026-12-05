#!/bin/bash
# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Authors: Robert Joseph George
#
# audit/bridge/h/run.sh STAGE: one release row's `h`, BridgeHRows.lean's row, in three stages
# (README.md), the (B1) literal layer (`lit`), the (B1) binary check (`checkb`), its four fields over the generated twins (`boxtw`)
# its CheckAtTwins module over them (`boxat`), the encoders of the header twins (`boxenc`) and of the input twins with the
# closed six-field module (`boxin`), the injectivity of the decoders (`boxinj`), the row's h through the closed module
# (`boxrow`) and the binary twin pT of the row's program input with its relation HpT (`boxpt`). Each stage is one run; `rocq` is the heavy one.
#
#   lean   compile the row's entry certificate, BridgeH.lean and BridgeHRows.lean over OLEANS (the library's oleans at
#          the chain's tree) and BRIDGE (the certify bridge oleans of a compose at that tree), then one lean4export of
#          the four theorems (their union closure) to OUT/out/h.ndjson.
#   piece  delta.py --over of h.ndjson against the exports the Rocq side already declares (OVER, colon-separated: the
#          c4 step's export, the prefix of the chain's delta export, ...), the pairs of box-export.sh step 3
#          (gen_sparse eqs, poly_export, roots_pairs), and split.py in Error Mode Skip with a Line Timeout per
#          declaration: OUT/rocq/H1.v = 'Require Export PREV.' + the import; OUT/rocq/H2.v = the release's proposition
#          at the row, Lean.eq (BridgeGeneralEntry_Entry_check Bridge.ImportStep.BridgeCertifyEntry_Certify5_identity
#          <the row's certificate>) Bool_true (ReleaseBox_Certify5_identity.v's lemma), by `exact` of the imported
#          BridgeH.Certify5_identity_checked, then Print Assumptions.
#   rocq   compile H1.v then H2.v with ROCQFLAGS (the -R/-Q of the plugin, Bridge and PREV's library); every output
#          line gets its UTC arrival date and time (ISO 8601, so an interval across midnight is right; the
#          plugin prints 'line N: NAME' when its parser reads a declaration's line, before the declaration's terms are
#          translated and checked); the times per declaration, the Skipping lines and H2's assumptions are
#          printed; H2's assumptions then go through the STRICT check (EXIT 3 if it fails).
#   report print the entry time, the time to the end of the import and the Skipping lines of a saved rocq log
#          (OUT/rocq/log/H1.log; LOG=H2 for H2's). It also reads older logs, whose stamps have no date
#          (HH:MM:SS.mmmZ): a stamp earlier than the one before it is taken as the next day.
#   lit    (B1) compile b1/Lit.v (HB1.Lit: lit : N -> Nat, the import's literal term as a function of the value, and its
#          theorems for every n) over the plugin PLUGIN's Lean.v, in OUT/b1, then print the assumptions of its 16
#          theorems: 15 must be closed under the global context, and lean_eq_of_eq, whose conclusion is Lean.eq, may
#          rely only on Lean.eq's definitional UIP (which the plugin's Lean.v sets; no axiom); then the STRICT check of
#          all 16 blocks against the trust list (Lean.eq@definitional-UIP is listed; EXIT 3 if it fails). Light
#          (about 5 s and 0.5 GB), but a Rocq job.
#   checkb (B1) compile b1/Lit.v and b1/CheckB.v (HB1.CheckB: checkAtB, checkAtB_sound and the theorems to the release's
#          h, a functor over the twin interface CheckAtTwins, for every program; CheckB_Id = the functor at the identity
#          instance IdTwins) in OUT/b1 with ROCQFLAGS over the rocq stage's H1.vo (HROW, default OUT/rocq), then print
#          the assumptions of its 11 theorems (in one walk: CheckB_all, one constant whose body names them) and of the
#          imported BridgeH_check_of_checkAt. The STRICT check decides (fail closed): each of the two blocks must
#          be closed under the global context or name only entries of audit/bridge/compose/trusted-assumptions.txt, by
#          their exact printed names (no suffix or short-name match); a missing log or block, an unread line or any
#          other entry fails the stage with EXIT 3. The RELATIVE line (whether CheckB_all's list is contained in
#          BridgeH_check_of_checkAt's, containment and not approval) is a report only. A Rocq job (H1 is loaded twice:
#          about 6 GB).
#   boxtw  (B1) compile b1/decops in OUT/decops (the operation layer's OpsBase, OpsNat, OpsDiv, which the generated twins Require, and OpsIte,
#          whose ite_R_dec the generator's later closures name; and b1/decx in OUT/decx, logical root DecX, when the
#          tree has it: the DecX modules that the generator's later closures Require; every
#          stage's compile has the DecX root), b1/BoxT9.v and b1/BoxT19.v (extracts of the
#          generated binary twins; each header names its source) and b1/BoxTwins.v (four of CheckAtTwins' six fields
#          over BoxT19's twins, each relation proved for every argument) in OUT/b1 over the checkb stage's outputs there
#          (run checkb first, same OUT and HROW), then print the assumptions of BoxTwins' 17 constants in one walk
#          (BoxT_all): the STRICT check decides (as for checkb, EXIT 3 if it fails); the RELATIVE line against the
#          reference list that checkb printed for BridgeH_check_of_checkAt is a report only. A Rocq job (H1 is loaded
#          three times: about 6 GB).
#   boxat  (B1) compile b1/BoxCheckAt.v (progInB over the generated twins for every pair of header twins, the module type
#          BoxGoals of the three twins the generator does not give yet, and the CheckAtTwins module over them as a functor
#          of BoxGoals) in OUT/b1 over the boxtw stage's outputs there (run boxtw first, same OUT and HROW), then print
#          the assumptions of its 9 constants in one walk (BoxA_all): the STRICT check decides (as for checkb,
#          EXIT 3 if it fails); the RELATIVE line against checkb's reference list is a report only. A Rocq job (about 6
#          GB).
#   boxenc (B1) check that b1/BoxEnc.v is b1/mkenc.py's output over b1/BoxT19.v (the encoders into the generated twins of the 24
#          types under HeaderBoundary, each proved for every value), compile it and b1/BoxCheckAtE.v (the header twins
#          as the encoder's twins of the two literals, and CheckB over the generated twins as a functor of the one twin left,
#          inputB) in OUT/b1 over the boxat stage's outputs there (run boxat first, same OUT and HROW), then print the
#          assumptions of their constants in one walk (BoxE_all): the STRICT check decides (as for checkb, EXIT 3
#          if it fails); the RELATIVE line against checkb's reference list is a report only. A Rocq job (about 6 GB).
#   boxin  (B1) check that b1/BoxEncI.v is b1/mkenc.py's output over b1/BoxT19.v at Closing.Input with --have HB1.BoxEnc
#          (the encoders of the types under Closing.Input that b1/BoxEnc.v does not have, each proved for every value),
#          compile it and b1/BoxCheckAtI.v (inputB as the encoding of Certificate.input? at the decoded certificate, and
#          the closed CheckAtTwins module over the generated twins with all six fields, BoxCheckI) in OUT/b1 over the boxenc
#          stage's outputs there (run boxenc first, same OUT and HROW), then print the assumptions of their constants in
#          one walk (BoxI_all): the STRICT check decides (as for checkb, EXIT 3 if it fails); the RELATIVE line
#          against checkb's reference list is a report only. A Rocq job (about 6 GB).
#   boxinj (B1) check that b1/BoxInj.v, b1/BoxInjI.v, b1/BoxInjC.v and b1/BoxInjP.v are b1/mkinj.py's outputs
#          over b1/BoxT19.v (the injectivity of the twins' decoders, one theorem per decoder family, for every pair of twins:
#          at HeaderBoundary, then Closing.Input, then Certificate, Scalar and UInt32, then ProgramInput, each with
#          --have of the earlier ones), compile them in OUT/b1 over the boxtw stage's outputs there (run boxtw first,
#          same OUT and HROW), then print the assumptions of their theorems in one walk (BoxJ_all): the STRICT check
#          decides (as for checkb, EXIT 3 if it fails); the RELATIVE line against checkb's reference list is a
#          report only. A Rocq job (about 6 GB).
#   boxrow (B1) check that b1/BoxEncC.v and b1/BoxEncP.v are b1/mkenc.py's outputs over b1/BoxT19.v (the
#          encoders of the certificate's, the scalar's and UInt32's types, then of the program input's, with --have of
#          the earlier ones), compile them and audit/bridge/certify/params/release/ReleaseH_Certify5_identity.v (the
#          row's h through BoxCheckI.B.C.entry_h_of_checkAtB, its six decoding premises proved, its two computation
#          premises H1 and H2 explicit hypotheses) in OUT/b1 over the boxin and boxinj stages' outputs there (run both
#          first, same OUT and HROW), then print the assumptions of their constants in one walk (BoxR_all): the STRICT
#          check decides (as for checkb, EXIT 3 if it fails); the RELATIVE line against checkb's reference list is
#          a report only. A Rocq job (about 6 GB).
#   boxpt  (B1, H2) check that b1/BoxPT.v is b1/mkpt.py's output over b1/BoxEnc.v and b1/BoxEncP.v (pT, a
#          closed twin of the row's program input whose one literal >= 5000, 18446744073709551615, is binary; HpT :
#          dec pT = Entry_input E from the path's relations, no conversion of the literal; PT_encP_eq_pT : RowH_pB = pT
#          by b1/BoxInjP.v; the non-vacuity check PT_leaf_pT), compile it in OUT/b1 over the boxinj and boxrow stages'
#          outputs there (run both first, same OUT and HROW), then print the assumptions of its constants in one walk
#          (BoxP_all): the STRICT check decides (EXIT 3 if it fails); the RELATIVE line against checkb's
#          reference list is a report only. A Rocq job (about 7 GB, about 1 min).
#   selftest  run report on two fixed logs whose one declaration runs from 23:59:50Z to 00:00:10Z (one log with
#          dated stamps, one in the undated form) and check that both read 20.0 s.
#   recheck [STAGE...]  the STRICT checks (and the RELATIVE reports) again over the assumption logs that the
#          stages saved in OUT/b1/log (default stages: lit checkb boxtw boxat boxenc boxin boxinj boxrow; boxpt when
#          named; rocq reads OUT/rocq/log/H2.log when named), without a compile: EXIT 0 if every named stage's STRICT check passes, 3 if
#          one fails, 1 if a log is missing. Python only.
#   stricttest  run strict() and gate() on 20 fixed logs in OUT/stricttest against the real trust list (closed, listed
#          entries in each printed form, no log, no block, two blocks, a missing named block, an unlisted axiom, an
#          unlisted flag, a short name, a wrong kind, an unread line, a line after a closed block, an empty block,
#          stamped logs, the second of two blocks, and the gate's 0 and 3) and check each verdict.
#
# Exit codes: 0 the stage passed; 1 a compile, a missing input or a file check failed; 3 every compile and file check
# passed but the STRICT check failed: later stages only need the files, so they can run over a stage that exited
# 3 for development, never as release evidence. With the committed trust list, checkb, boxtw, boxat, boxin, boxinj
# and boxrow exit 3 (flags of CertBox's own constants and two ImportStep ones, all unlisted) until they are approved
# or removed (lit, boxenc and boxpt pass; README.md, Trust); no list is widened by this script.
#
# Python, Lean and Rocq only; no server, no network. Paths come from the environment (README.md lists
# them). The repository's scripts run from the repository root (ROOT, default: this file's ../../..).
set -u
S=${1:-}; ROOT=${ROOT:-$(cd "$(dirname "$0")/../../.." && pwd)}; HD=$ROOT/audit/bridge/h
# selftest and stricttest without OUT: a temporary OUT, removed at exit
case "$S" in selftest|stricttest) [ -n "${OUT:-}" ] || { OUT=$(mktemp -d); trap 'rm -rf "$OUT"' EXIT; };; esac
OUT=${OUT:?OUT: the work directory}; mkdir -p $OUT/lean $OUT/out $OUT/log $OUT/rocq/log $OUT/decx
# HROW: the directory of the H1.vo that checkb and the later stages load (default the rocq stage's)
HROW=${HROW:-$OUT/rocq}
now() { date -u +%Y-%m-%dT%H:%M:%S.%NZ; }; m5() { md5sum < $1 | cut -c1-12; }
T=LeanCodegen_2e_EndToEnd_2e_Examples_2e_identity
report() { # report LOG: the entry time and the check time of each BridgeH. or certificate declaration of a stamped log
  python3 - "$1" <<'PY'
import re, sys
from datetime import datetime, timezone
rows = [l.rstrip("\n") for l in open(sys.argv[1], errors="replace")]
# Each row's stamp as seconds on one time line. A dated stamp (2026-11-24T23:59:50.000Z) is exact; an undated one
# (23:59:50.000Z, in older logs) is a time of day, and a time of day below the one before it starts the next day
# (the log is written in arrival order), so an interval across midnight is not negative.
abs_t, day, last = [], 0, None
for l in rows:
    t = l.partition(" ")[0]
    if re.fullmatch(r"\d{4}-\d\d-\d\dT\d\d:\d\d:\d\d(\.\d+)?Z", t):
        v = datetime.fromisoformat(t[:-1]).replace(tzinfo=timezone.utc).timestamp()
    elif re.fullmatch(r"\d\d:\d\d:\d\d(\.\d+)?Z", t):
        h, m, s = t[:-1].split(":"); v = int(h) * 3600 + int(m) * 60 + float(s)
        if last is not None and v + day * 86400 < last: day += 1
        v += day * 86400
    else:
        v = last
    abs_t.append(v); last = v if v is not None else last
def body(k): return rows[k].partition(" ")[2]
for i, l in enumerate(rows):
    t, _, msg = l.partition(" ")
    m = re.match(r"line (\d+): (\S+)", msg)
    if m and m.group(2).startswith(("BridgeH.", "LeanCodegenEntryCertificate.")):
        # the plugin prints 'line N: NAME' when it starts the declaration and 'Done!' when its Lean Import ends
        j = next((k for k in range(i + 1, len(rows)) if body(k).startswith("Done!")), None)
        d = "%.1f s to the end of its import" % (abs_t[j] - abs_t[i]) if j else "open (the job ended in it)"
        n = next((body(k) for k in range(i + 1, j if j else len(rows)) if body(k).strip()), "")
        print("h rocq: entry %s at %s, %s; %s" % (m.group(2), t, d, ("first message: " + n[:120]) if n else "no message"))
sk = [l for l in rows if "Skipping" in l]
print("h rocq: %d Skipping lines%s" % (len(sk), "".join("\nh rocq: " + s[:220] for s in sk)))
PY
}
LT="lit_Nat_of_N N_of_Nat_lit lit_N_of_Nat lit_inj lit_zero lit_succ lit_double lit_succ_double elim_lit_zero elim_lit_succ"
LT="$LT elim_lit_succ_cases elim_lit_succ_nd Nat_rect_lit_zero Nat_rect_lit_succ Nat_rect_lit_succ_dep lean_eq_of_eq"
litk() { local k=0 t; for t in $LT; do echo $k $t; k=$((k + 1)); done; } # the K NAME pairs of lit's blocks
THMS="BridgeH.check_of_checkAt BridgeH.Certify5_identity_checkAt BridgeH.Certify5_identity_target BridgeH.Certify5_identity_checked"
relative() { # relative STAGE LOG REFLOG NAME DESC: a REPORT, never a pass: whether LOG's one Print
  # Assumptions block (NAME's) is closed or lists only lines of REFLOG's last block (BridgeH_check_of_checkAt's, printed
  # by checkb). It says nothing about approval and its status decides nothing: strict() is the gate
  python3 - "$@" <<'PY'
import re, sys
stage, log, reflog, name, desc = sys.argv[1:6]
def blocks(path):
    bs = []
    try: ls = open(path).readlines()
    except OSError as e: return [["no log %s (%s)" % (path, e.strerror)]]
    for l in ls:
        l = l.rstrip()
        if not l.strip() or l.startswith("TIME_") or re.match(r"Chars \d+ - \d+ .* secs ", l): continue
        if l.strip() == "Closed under the global context": bs.append(None)
        elif l.strip() == "Axioms:": bs.append([])
        elif bs and bs[-1] is not None: bs[-1].append(l.strip())
        else: bs.append(["unexpected line: " + l.strip()])
    return bs
b, rb = blocks(log), blocks(reflog)
bad = [] if len(b) == 1 else ["%d blocks in %s for %s" % (len(b), log, name)]
ref = set(rb[-1] or []) if rb else set()
extra = [x for x in (b[0] if b and b[0] else []) if x not in ref]
if extra: bad.append("%s: %d lines not in BridgeH_check_of_checkAt's: %s" % (name, len(extra), "; ".join(extra[:5])))
print(("h %s: RELATIVE report (not a pass; the STRICT check decides): %s (%s) is closed under the global context" % (stage, name, desc) if b and b[0] is None else
       "h %s: RELATIVE report (not a pass; the STRICT check decides): %s (%s) lists %d distinct lines, all among the %d "
       "lines of BridgeH_check_of_checkAt's list (checkb's reference)" % (stage, name, desc, len(set(b[0])), len(ref)))
      if not bad else "h %s: RELATIVE report (not a pass; the STRICT check decides): not contained: " % stage + " | ".join(bad))
sys.exit(0)
PY
}
# The check files (CheckBCheck.v, every box stage's, and the piece stage's H2.v) Require HRow.H1 without Import:
# under its Import Print Assumptions printed Bridge.ImportStep's constants bare (True, HEq_inst1, propext), never
# their listed names ImportStep.True, ImportStep.HEq_inst1, ImportStep.propext; without it each constant prints
# qualified, by the shortest name that denotes it there (ImportStep.True; S000.Std_Refl_mk for CertBox's own), and
# strict() matches the list by that exact name.
strict() { # strict STAGE LOG NBLOCKS K NAME [K NAME]...: the STRICT check, the gate of
  # every stage that prints assumptions: LOG must hold exactly NBLOCKS Print Assumptions blocks, and each K-th block
  # (0-based, NAME's) passes only if it is closed under the global context or every entry of it is in
  # audit/bridge/compose/trusted-assumptions.txt by its exact printed name (an axiom as NAME, a flag as NAME@<kind>,
  # check_assumptions.py's form). It FAILS CLOSED: on a missing log or block, on a wrong block count, on any line it
  # cannot read (inside a block or outside one), and on every entry the list does not name exactly (no suffix or
  # short-name match: a name the list has only under another module, ImportStep.propext for a printed propext, is not
  # approved). No list is widened here. Exit 0 iff every named block passes; the short-name count and
  # the inventory.tsv NOT LISTED rows are printed for information only
  python3 - $ROOT/audit/bridge/compose/trusted-assumptions.txt $ROOT/audit/bridge/flags/inventory.tsv "$@" <<'PY'
import re, sys, collections, hashlib
trust, invf, stage, log, nb = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4], int(sys.argv[5])
want = [(int(sys.argv[i]), sys.argv[i + 1]) for i in range(6, len(sys.argv), 2)]
tb = open(trust, 'rb').read()
tr = set(l.split()[0] for l in tb.decode().splitlines() if l.strip() and not l.lstrip().startswith('#'))
tag = 'trusted-assumptions.txt %s, %d entries' % (hashlib.md5(tb).hexdigest()[:12], len(tr))
def say(verdict, name, msg): print('h %s: STRICT check %s: %s: %s (%s)' % (stage, verdict, name, msg, tag))
try:
    raw = [l.rstrip('\n') for l in open(log, errors='replace')]
except OSError as e:
    for k, name in want: say('FAILED', name, 'no log %s (%s): no evidence' % (log, e.strerror))
    sys.exit(1)
# the stamp of the rocq stage's logs (an ISO date-time or a time of day, then one space) is not part of the line
ST = re.compile(r'^(?:\d{4}-\d\d-\d\dT)?\d\d:\d\d:\d\d(?:\.\d+)?Z (.*)$')
L = []
for n, l in enumerate(raw, 1):
    m = ST.match(l); l = m.group(1) if m else l
    if not l.strip() or re.match(r'Chars \d+ - \d+ \[.*\] [0-9.]+ secs ', l) or re.fullmatch(r'TIME_[0-9.]+_s_MAXRSS_[0-9]+_KB', l):
        continue
    L.append((n, l))
HEADS = ('Axioms:', 'Closed under the global context')
idx = [i for i, (_, l) in enumerate(L) if l in HEADS]
bad_all = []
if len(idx) != nb:
    bad_all.append('%d Print Assumptions blocks in %s, expected %d: missing or extra evidence' % (len(idx), log, nb))
if idx and idx[0] > 0 or not idx and L:
    n, l = L[0]
    bad_all.append('%d unread lines before the first block (%s:%d %r)' % (idx[0] if idx else len(L), log, n, l[:120]))
ID = r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*"
FORMS = [('definitional-UIP', re.compile(r'^(' + ID + r') relies on definitional UIP\.$')),
         ('unsafe-hierarchy', re.compile(r'^(' + ID + r') relies on an unsafe hierarchy\.$')),
         ('assumed-positive', re.compile(r'^(' + ID + r') is assumed to be positive\.$')),
         ('assumed-guarded', re.compile(r'^(' + ID + r') is assumed to be guarded\.$')),
         ('axiom', re.compile(r'^(' + ID + r') : (\S.*)$'))]
inv = [l.rstrip('\n').split('\t') for l in open(invf)]
nl = set(dict(zip(inv[0], r))['rocq_path'].split('.')[-1] for r in inv[1:] if dict(zip(inv[0], r)).get('status') == 'NOT LISTED')
short = set(x.split('.')[-1] for x in tr)
fail = False
for k, name in want:
    if bad_all or k >= len(idx):
        say('FAILED', name, '; '.join(bad_all) or 'no block %d in %s: no evidence' % (k, log)); fail = True; continue
    s = idx[k]; e = idx[k + 1] if k + 1 < len(idx) else len(L)
    if L[s][1] != 'Axioms:':
        if e > s + 1:
            n, l = L[s + 1]; say('FAILED', name, 'a line after "Closed under the global context" (%s:%d %r)' % (log, n, l[:120])); fail = True
        else:
            say('passed', name, 'closed under the global context')
        continue
    # one entry per line at column 0; an indented line continues the entry above (Rocq wraps long entries)
    ents, unread = [], []
    for n, l in L[s + 1:e]:
        if l[:1].isspace():
            if ents: ents[-1][1] += ' ' + l.strip()
            else: unread.append((n, l))
        else: ents.append([n, l.strip()])
    keys = []
    for n, t in ents:
        for kind, rx in FORMS:
            m = rx.match(t)
            if m: keys.append((kind, m.group(1) if kind == 'axiom' else m.group(1) + '@' + kind)); break
        else: unread.append((n, t))
    if not ents and not unread: unread.append((L[s][0], '"Axioms:" with no entry'))
    out = sorted(set(k2 for _, k2 in keys if k2 not in tr))
    cnt = collections.Counter(kind for kind, _ in set(keys))
    sn = [k2 for k2 in out if k2.split('.')[-1] not in short]
    info = '; by short name (information only): %d not listed, %d of them inventory.tsv NOT LISTED rows' % (
        len(sn), sum(1 for k2 in sn if k2.split('@')[0].split('.')[-1] in nl))
    desc = '%d distinct entries (%s)' % (len(set(keys)), ', '.join('%d %s' % (v, c) for c, v in sorted(cnt.items())) or 'none')
    if out or unread:
        fail = True
        say('FAILED', name, '%s; %d NOT in the list by exact name: %s%s%s' % (
            desc, len(out), ' '.join(out[:8]) + (' ...' if len(out) > 8 else ''),
            '; %d unread lines, first %s:%d %r' % (len(unread), log, unread[0][0], unread[0][1][:100]) if unread else '', info))
    else:
        say('passed', name, '%s, every one in the list by exact name' % desc)
sys.exit(1 if fail else 0)
PY
}
gate() { # gate STAGE LOG NAME DESC: a box stage's end: the RELATIVE report against checkb's reference list, then the
  # STRICT check of LOG's one block, which decides: 0 if it passes, 3 if it fails
  relative "$1" "$2" log/CheckBCheck.log "$3" "$4"
  strict "$1" "$2" 1 0 "$3" || return 3
}
case "$S" in
lean)
  : "${OLEANS:?}" "${BRIDGE:?}" "${TC:?TC: the Lean toolchain directory}" "${EXPORT:?EXPORT: the lean4export binary}"
  echo "h lean: start $(now), $($TC/bin/lean --version | head -1); OLEANS $OLEANS; BRIDGE $BRIDGE"
  rm -rf $OUT/lean; mkdir -p $OUT/lean/LeanCodegenEntryCertificate
  LP=$OLEANS:$OUT/lean:$TC/lib/lean; LQ=$OLEANS:$OUT/lean:$BRIDGE:$TC/lib/lean
  comp() { # comp MODULE SOURCE PATH ROOT
    LEAN_PATH=$3 /usr/bin/time -f 'TIME_%e_s_MAXRSS_%M_KB' $TC/bin/lean --root=$4 -o $OUT/lean/$1.olean $2 > $OUT/log/$(basename $1).log 2>&1; local r=$?
    echo "h lean: $1 rc $r at $(now): $(grep -c 'error' $OUT/log/$(basename $1).log) error line(s); $(grep -A1 'axioms' $OUT/log/$(basename $1).log | tr '\n' ' ' | cut -c1-200); $(tail -1 $OUT/log/$(basename $1).log)"
    [ $r = 0 ] || { grep -A4 'error' $OUT/log/$(basename $1).log | head -30 | cut -c1-300; echo "h lean: EXIT 1"; exit 1; }; }
  comp LeanCodegenEntryCertificate/$T $ROOT/audit/bridge/certify/entry/LeanCodegenEntryCertificate/$T.lean $LP $ROOT/audit/bridge/certify/entry
  comp BridgeH $HD/BridgeH.lean $LP $HD
  comp BridgeHRows $HD/BridgeHRows.lean $LQ $HD
  LEAN_PATH=$LQ /usr/bin/time -f 'TIME %e MAXRSS %M' $EXPORT BridgeHRows -- $THMS > $OUT/out/h.ndjson 2> $OUT/log/export.log; r=$?
  echo "h lean: lean4export rc $r at $(now): $(wc -l < $OUT/out/h.ndjson) lines, md5 $(m5 $OUT/out/h.ndjson), $(tail -1 $OUT/log/export.log)"
  [ $r = 0 ] || { echo "h lean: EXIT 1"; exit 1; }
  echo "h lean: end $(now), EXIT 0";;
piece)
  : "${OVER:?OVER: the exports already declared, colon-separated}" "${PREV:?PREV: the Rocq module H1.v extends}" "${HEADER:?HEADER: a .v file whose lines 1-3 and 5-6 are the header of the chain}"
  echo "h piece: start $(now); h.ndjson $(m5 $OUT/out/h.ndjson); OVER $OVER; PREV $PREV"
  rm -f $OUT/rocq/*.v $OUT/rocq/*.vo* $OUT/rocq/*.glob $OUT/out/delta-h.ndjson
  cd $ROOT || exit 1
  /usr/bin/time -f 'TIME %e MAXRSS %M' python3 audit/bridge/box/delta.py --over $OUT/out/h.ndjson $OUT/out/delta-h.ndjson $(echo $OVER | tr ':' ' ') > $OUT/log/delta.log 2>&1; r=$?
  echo "h piece: delta rc $r: $(grep '^delta' $OUT/log/delta.log | tail -1 | cut -c1-300); $(tail -1 $OUT/log/delta.log)"; [ $r = 0 ] || { echo "h piece: EXIT 1"; exit 1; }
  cp audit/bridge/uint/*.v audit/bridge/lcnf/*.v audit/bridge/roots/*.v $OUT/rocq/
  set -f
  python3 audit/bridge/scripts/ndjson_names.py $OUT/out/delta-h.ndjson > $OUT/log/names.txt
  declared=$(awk '{print $3}' $OUT/log/names.txt); echo "$declared" > $OUT/log/declared.txt
  echo "h piece: the delta declares $(grep -c . $OUT/log/declared.txt) names: $(awk '{print $2}' $OUT/log/names.txt | sort | uniq -c | tr -s ' ' | tr '\n' ',')"
  . audit/bridge/roots/lists.sh
  eqp=$(python3 audit/bridge/roots/gen_sparse.py eqs $OUT/out/h.ndjson $OUT/rocq --declared $OUT/log/declared.txt 2> $OUT/log/eqs.txt) || { cat $OUT/log/eqs.txt; echo "h piece: gen_sparse FAILED; EXIT 1"; exit 1; }
  poly_export $OUT/out/h.ndjson $OUT/rocq $OUT/log/declared.txt 2> $OUT/log/poly.txt || { cat $OUT/log/poly.txt; echo "h piece: poly_export FAILED; EXIT 1"; exit 1; }
  has() { echo "$declared" | grep -qxF "$1"; }
  pairs=""; roots_pairs; pairs="$pairs $eqp"
  lim() { case "$1" in BridgeH.Certify5_identity_checkAt*|BridgeH.Certify5_identity_target*|LeanCodegenEntryCertificate.*) echo ${HLIM:-900};; *) echo 240;; esac; }
  sl=""; for n in $(cat $OUT/log/declared.txt); do sl="$sl @slow=$n:$(lim $n)"; done
  python3 audit/bridge/uint/split.py $OUT/out/delta-h.ndjson $OUT/rocq/Full_h.v Skip - $pairs $sl > $OUT/log/split.txt 2>&1 || { cat $OUT/log/split.txt; echo "h piece: split.py FAILED; EXIT 1"; exit 1; }
  set +f
  { sed -n 1,3p $HEADER; echo "Require Export $PREV."; sed -n 5,6p $HEADER; sed 1d $OUT/rocq/Full_h.v; } > $OUT/rocq/H1.v
  cat > $OUT/rocq/H2.v <<'V'
(* audit/bridge/h/run.sh piece: the release's proposition `h` at the row Certify5_identity
   (params/release/ReleaseBox_Certify5_identity.v's lemma; its entry is
   Bridge.ImportStep.BridgeCertifyEntry_Certify5_identity), by the imported Lean theorem
   BridgeH.Certify5_identity_checked. *)
From LeanImport Require Import Lean.
Require Bridge.ImportStep.
Require HRow.H1.
Lemma h_Certify5_identity :
  LeanImport.Lean.eq
    (HRow.H1.BridgeGeneralEntry_Entry_check Bridge.ImportStep.BridgeCertifyEntry_Certify5_identity
       HRow.H1.LeanCodegenEntryCertificate_LeanCodegen_EndToEnd_Examples_identity_certificate)
    Bridge.ImportStep.Bool_true.
Proof. exact HRow.H1.BridgeH_Certify5_identity_checked. Qed.
Print Assumptions h_Certify5_identity.
V
  echo "h piece: H1.v $(m5 $OUT/rocq/H1.v) ($(grep -c '^Lean Import ' $OUT/rocq/H1.v) import ranges, $(grep -m1 'Error Mode' $OUT/rocq/H1.v)), H2.v $(m5 $OUT/rocq/H2.v); end $(now), EXIT 0";;
rocq)
  : "${ROCQFLAGS:?ROCQFLAGS: the -R/-Q/-I flags of the plugin, Bridge and PREV}" "${HT:=3600}"
  cd $OUT/rocq || exit 1
  stamp() { while IFS= read -r l; do printf '%s %s\n' "$(date -u +%Y-%m-%dT%H:%M:%S.%3NZ)" "$l"; done; }
  echo "h rocq: start $(now); H1.v $(m5 H1.v), H2.v $(m5 H2.v); compile timeouts H1 $HT s, H2 600 s"
  rm -f H1.vo* H1.glob H2.vo* H2.glob log/H1.log log/H2.log
  timeout -k 20 $HT /usr/bin/time -f 'TIME_%e_s_MAXRSS_%M_KB' rocq compile -w -register-all $ROCQFLAGS -R $OUT/rocq HRow H1.v 2>&1 | stamp > log/H1.log; rc=${PIPESTATUS[0]}
  echo "h rocq: H1 end $(now), rc $rc, $(tail -1 log/H1.log | cut -c1-200)"
  report log/H1.log
  [ $rc = 0 ] || { echo "h rocq: end $(now), EXIT $rc"; exit $rc; }
  timeout -k 20 600 /usr/bin/time -f 'TIME_%e_s_MAXRSS_%M_KB' rocq compile -w -register-all $ROCQFLAGS -R $OUT/rocq HRow H2.v 2>&1 | stamp > log/H2.log; r2=${PIPESTATUS[0]}
  echo "h rocq: H2 end $(now), rc $r2, $(tail -1 log/H2.log | cut -c1-200)"
  grep -a -A12 'Axioms:\|Closed under' log/H2.log | head -40 | cut -c1-300 | sed 's/^/h rocq: assumptions: /'
  [ $r2 = 0 ] || grep -a -i -A3 'error' log/H2.log | head -20 | cut -c1-300 | sed 's/^/h rocq: H2: /'
  # the gate: H2's one block against the approved list
  [ $r2 != 0 ] || strict rocq log/H2.log 1 0 h_Certify5_identity || r2=3
  echo "h rocq: end $(now), EXIT $r2"; exit $r2;;
report) report $OUT/rocq/log/${LOG:-H1}.log;;
lit) # (B1): b1/Lit.v over PLUGIN's Lean.v, then the assumptions of its theorems
  : "${PLUGIN:?PLUGIN: the plugin directory, whose src holds Lean.vo and lean_import.cmxs}"
  mkdir -p $OUT/b1/log && cp $HD/b1/Lit.v $OUT/b1/Lit.v && cd $OUT/b1 || exit 1
  { echo "From HB1 Require Import Lit."; for t in $LT; do echo "Print Assumptions $t."; done; } > LitCheck.v
  echo "h lit: start $(now); Lit.v $(m5 Lit.v), plugin Lean.vo $(m5 $PLUGIN/src/Lean.vo), cmxs $(m5 $PLUGIN/src/lean_import.cmxs)"
  rm -f Lit.vo* Lit.glob LitCheck.vo* LitCheck.glob
  for f in Lit LitCheck; do
    timeout -k 10 300 /usr/bin/time -f 'TIME_%e_s_MAXRSS_%M_KB' rocq compile -w -register-all -Q $PLUGIN/src LeanImport -I $PLUGIN/src -R $OUT/b1 HB1 $f.v > log/$f.log 2>&1; r=$?
    echo "h lit: $f.v rc $r, $(tail -1 log/$f.log)"; [ $r = 0 ] || { sed 's/^/h lit: /' log/$f.log | head -20; echo "h lit: end $(now), EXIT $r"; exit $r; }
  done
  echo "h lit: compiled $(now)"
  # one Print Assumptions block per theorem, in LT order: 'Closed under the global context', or 'Axioms:' and its lines
  python3 - "$LT" log/LitCheck.log <<'PY'; r=$?
import sys
names, uip = sys.argv[1].split(), {"lean_eq_of_eq"}
blocks = []
for l in open(sys.argv[2]):
    l = l.strip()
    if not l or l.startswith("TIME_"): continue
    if l == "Closed under the global context": blocks.append(None)
    elif l == "Axioms:": blocks.append([])
    elif blocks and blocks[-1] is not None: blocks[-1].append(l)
    else: blocks.append(["unexpected line: " + l])
bad = [] if len(blocks) == len(names) else ["%d blocks for %d theorems" % (len(blocks), len(names))]
for n, b in zip(names, blocks):
    if b is None or (n in uip and b == ["Lean.eq relies on definitional UIP."]): continue
    bad.append("%s: %s" % (n, "; ".join(b)))
c = sum(1 for b in blocks if b is None)
print("h lit: %d of %d theorems closed under the global context; %s: only Lean.eq's definitional UIP (no axiom)"
      % (c, len(names), ", ".join(sorted(uip))) if not bad else "h lit: NOT ACCEPTED: " + " | ".join(bad))
sys.exit(1 if bad else 0)
PY
  # the gate: every block against the approved list as well (lean_eq_of_eq's Lean.eq@definitional-UIP is listed)
  strict lit log/LitCheck.log $(echo $LT | wc -w) $(litk) || [ $r != 0 ] || r=3
  echo "h lit: Lit.vo $(m5 Lit.vo); end $(now), EXIT $r"; exit $r;;
checkb) # (B1): b1/Lit.v and b1/CheckB.v over H1 (HRow.H1), then the assumptions of CheckB's theorems
  : "${ROCQFLAGS:?ROCQFLAGS: the -R/-Q/-I flags of the plugin, Bridge and PREV}"
  [ -f $HROW/H1.vo ] || { echo "h checkb: no $HROW/H1.vo (the rocq stage's output); EXIT 1"; exit 1; }
  mkdir -p $OUT/b1/log && cp $HD/b1/Lit.v $HD/b1/CheckB.v $OUT/b1/ && cd $OUT/b1 || exit 1
  CB="CheckB_listmap_id CheckB_checkAt_unfold CheckB_target_unfold CheckB_check_congr CheckB_Id.checkAtB__R CheckB_Id.checkAtB_sound"
  CB="$CB CheckB_Id.targetB__R CheckB_Id.targetB_sound CheckB_Id.checkB_sound CheckB_Id.entry_h_of_checkAtB CheckB_Id_checkAtB_eq"
  # Print Assumptions walks every body below a name with no memo across calls, and below checkAt that is the whole
  # pipeline: one constant whose body names the 11 theorems gets their assumptions in one walk
  { echo "From HB1 Require Import CheckB."; echo "Require HRow.H1."; echo "Definition CheckB_all : Logic.True :="
    for t in $CB; do echo "  let _ := @$t in"; done; echo "  Logic.I."
    for t in CheckB_all HRow.H1.BridgeH_check_of_checkAt; do echo "Print Assumptions $t."; done; } > CheckBCheck.v
  echo "h checkb: start $(now); Lit.v $(m5 Lit.v), CheckB.v $(m5 CheckB.v), H1.vo $(m5 $HROW/H1.vo)"
  rm -f Lit.vo* Lit.glob CheckB.vo* CheckB.glob CheckBCheck.vo* CheckBCheck.glob
  for f in Lit CheckB CheckBCheck; do
    timeout -k 10 ${CT:-900} /usr/bin/time -f 'TIME_%e_s_MAXRSS_%M_KB' rocq compile -w -register-all $ROCQFLAGS -R $HROW HRow -R $OUT/b1 HB1 $f.v > log/$f.log 2>&1; r=$?
    echo "h checkb: $f.v rc $r, $(tail -1 log/$f.log)"; [ $r = 0 ] || { sed 's/^/h checkb: /' log/$f.log | grep -v '^h checkb: TIME_' | tail -30 | cut -c1-300; echo "h checkb: end $(now), EXIT $r"; exit $r; }
  done
  echo "h checkb: compiled $(now)"
  # two Print Assumptions blocks: CheckB_all's (the 11 theorems), then BridgeH_check_of_checkAt's (the reference);
  # the lines of rocq compile -time (when ROCQFLAGS has it) are skipped
  python3 - "CheckB_all" log/CheckBCheck.log <<'PY'
import re, sys
names = sys.argv[1].split()
blocks = []
for l in open(sys.argv[2]):
    l = l.rstrip()
    if not l.strip() or l.startswith("TIME_") or re.match(r"Chars \d+ - \d+ .* secs ", l): continue
    if l.strip() == "Closed under the global context": blocks.append(None)
    elif l.strip() == "Axioms:": blocks.append([])
    elif blocks and blocks[-1] is not None: blocks[-1].append(l.strip())
    else: blocks.append(["unexpected line: " + l.strip()])
bad = [] if len(blocks) == len(names) + 1 else ["%d blocks for %d names and the reference" % (len(blocks), len(names))]
ref = set(blocks[-1] or []) if blocks else set()
for n, b in zip(names, blocks):
    if b is None: continue
    extra = [x for x in b if x not in ref]
    if extra: bad.append("%s: %d lines not in BridgeH_check_of_checkAt's: %s" % (n, len(extra), "; ".join(extra[:5])))
c = sum(1 for b in blocks[:len(names)] if b is None)
uip = sorted(x for x in ref if x.endswith("relies on definitional UIP."))
print(("h checkb: RELATIVE report (not a pass; the STRICT check decides): CheckB_all (the 11 theorems) is closed under the global context" if c else
       "h checkb: RELATIVE report (not a pass; the STRICT check decides): CheckB_all (the 11 theorems) lists only lines "
       "of BridgeH_check_of_checkAt's %d-line list (%d definitional-UIP lines: %s)" % (len(ref), len(uip), " ".join(x.split()[0] for x in uip)))
      if not bad else "h checkb: RELATIVE report (not a pass; the STRICT check decides): not contained: " + " | ".join(bad))
sys.exit(0)
PY
  # the gate: both blocks, CheckB_all's and the imported reference's, against the approved list
  r=0; strict checkb log/CheckBCheck.log 2 0 CheckB_all 1 BridgeH_check_of_checkAt || r=3
  echo "h checkb: CheckB.vo $(m5 CheckB.vo); end $(now), EXIT $r"; exit $r;;
boxtw) # (B1): b1/decops, b1/BoxT9.v, b1/BoxT19.v and b1/BoxTwins.v over checkb's HB1.CheckB in OUT/b1, then
  # the assumptions of BoxTwins' 17 constants: the STRICT check decides
  : "${ROCQFLAGS:?ROCQFLAGS: the -R/-Q/-I flags of the plugin, Bridge and PREV}"
  for f in Lit.vo CheckB.v CheckB.vo log/CheckBCheck.log; do
    [ -f $OUT/b1/$f ] || { echo "h boxtw: no $OUT/b1/$f (the checkb stage's output); EXIT 1"; exit 1; }; done
  cmp -s $HD/b1/CheckB.v $OUT/b1/CheckB.v || { echo "h boxtw: $OUT/b1/CheckB.v is not b1/CheckB.v (rerun checkb); EXIT 1"; exit 1; }
  [ $OUT/b1/log/CheckBCheck.log -nt $HROW/H1.vo ] || { echo "h boxtw: checkb's log is older than $HROW/H1.vo (rerun checkb); EXIT 1"; exit 1; }
  mkdir -p $OUT/decops && cp $HD/b1/decops/Ops*.v $OUT/decops/ && { [ ! -d $HD/b1/decx ] || cp $HD/b1/decx/*.v $OUT/decx/; } && cp $HD/b1/BoxT9.v $HD/b1/BoxT19.v $HD/b1/BoxTwins.v $OUT/b1/ && cd $OUT/b1 || exit 1
  BT="BoxT_get BoxT_length_map BoxT_getElem_map BoxT_getElem_congr BoxT_ltT BoxT_len BoxT_lt BoxT_fe BoxT_fe__R BoxT_routeB"
  BT="$BT BoxT_routeB__R BoxT_routeCheckAtB BoxT_routeCheckAtB__R BoxT_identB BoxT_identB__R BoxT_fnB BoxT_fnB__R"
  { echo "From HB1 Require Import BoxTwins."; echo "Require HRow.H1."; echo "Definition BoxT_all : Logic.True :="
    for t in $BT; do echo "  let _ := @$t in"; done; echo "  Logic.I."; echo "Print Assumptions BoxT_all."; } > BoxTwinsCheck.v
  echo "h boxtw: start $(now); decops $(cat $OUT/decops/OpsBase.v $OUT/decops/OpsNat.v $OUT/decops/OpsDiv.v $OUT/decops/OpsIte.v | md5sum | cut -c1-12), BoxT9.v $(m5 BoxT9.v), BoxT19.v $(m5 BoxT19.v), BoxTwins.v $(m5 BoxTwins.v), CheckB.vo $(m5 CheckB.vo), H1.vo $(m5 $HROW/H1.vo)"
  rm -f $OUT/decops/*.vo* $OUT/decops/*.glob $OUT/decx/*.vo* $OUT/decx/*.glob BoxT9.vo* BoxT9.glob BoxT19.vo* BoxT19.glob BoxTwins.vo* BoxTwins.glob BoxTwinsCheck.vo* BoxTwinsCheck.glob
  for f in $OUT/decops/OpsBase $OUT/decops/OpsNat $OUT/decops/OpsDiv $OUT/decops/OpsIte BoxT9 BoxT19 BoxTwins BoxTwinsCheck; do
    timeout -k 10 ${CT:-900} /usr/bin/time -f 'TIME_%e_s_MAXRSS_%M_KB' rocq compile -w -register-all $ROCQFLAGS -R $HROW HRow -R $OUT/decops DecOps -R $OUT/decx DecX -R $OUT/b1 HB1 $f.v > log/${f##*/}.log 2>&1; r=$?
    echo "h boxtw: ${f#$OUT/}.v rc $r, $(tail -1 log/${f##*/}.log)"; [ $r = 0 ] || { sed 's/^/h boxtw: /' log/${f##*/}.log | grep -v '^h boxtw: TIME_' | tail -30 | cut -c1-300; echo "h boxtw: end $(now), EXIT $r"; exit $r; }
  done
  echo "h boxtw: compiled $(now)"
  # BoxT_all's one block against the reference: the last block of checkb's log (BridgeH_check_of_checkAt's, printed
  # with the same two imports, so the names read the same); the lines of rocq compile -time are skipped. A RELATIVE
  # report: it says that BoxTwins adds nothing to what BridgeH_check_of_checkAt already rests on, not that either list
  # is approved; strict() then checks the block against the approved list, and its verdict is the stage's
  gate boxtw log/BoxTwinsCheck.log BoxT_all "the 17 constants"; r=$?
  echo "h boxtw: BoxTwins.vo $(m5 BoxTwins.vo); end $(now), EXIT $r"; exit $r;;
boxat) # (B1): b1/BoxCheckAt.v over boxtw's HB1.BoxTwins in OUT/b1, then the assumptions of its 9
  # constants: the STRICT check decides
  : "${ROCQFLAGS:?ROCQFLAGS: the -R/-Q/-I flags of the plugin, Bridge and PREV}"
  for f in CheckB.vo BoxT19.v BoxT19.vo BoxTwins.v BoxTwins.vo log/CheckBCheck.log log/BoxTwinsCheck.log; do
    [ -f $OUT/b1/$f ] || { echo "h boxat: no $OUT/b1/$f (the boxtw stage's output); EXIT 1"; exit 1; }; done
  for f in CheckB.v BoxT19.v BoxTwins.v; do
    cmp -s $HD/b1/$f $OUT/b1/$f || { echo "h boxat: $OUT/b1/$f is not b1/$f (rerun checkb and boxtw); EXIT 1"; exit 1; }; done
  [ $OUT/b1/BoxTwins.vo -nt $HROW/H1.vo ] || { echo "h boxat: BoxTwins.vo is older than $HROW/H1.vo (rerun boxtw); EXIT 1"; exit 1; }
  cp $HD/b1/BoxCheckAt.v $OUT/b1/ && cd $OUT/b1 || exit 1
  BA="BoxA_hdrB BoxA_hdrB__R BoxA_helpers BoxA_header_unfold BoxA_headerB BoxA_headerB__R BoxA_progInB BoxA_progIn_unfold"
  BA="$BA BoxA_progInB__R"
  { echo "From HB1 Require Import BoxCheckAt."; echo "Require HRow.H1."; echo "Definition BoxA_all : Logic.True :="
    for t in $BA; do echo "  let _ := @$t in"; done; echo "  Logic.I."; echo "Print Assumptions BoxA_all."; } > BoxCheckAtCheck.v
  echo "h boxat: start $(now); BoxCheckAt.v $(m5 BoxCheckAt.v), BoxTwins.vo $(m5 BoxTwins.vo), BoxT19.vo $(m5 BoxT19.vo), H1.vo $(m5 $HROW/H1.vo)"
  rm -f BoxCheckAt.vo* BoxCheckAt.glob BoxCheckAtCheck.vo* BoxCheckAtCheck.glob
  for f in BoxCheckAt BoxCheckAtCheck; do
    timeout -k 10 ${CT:-900} /usr/bin/time -f 'TIME_%e_s_MAXRSS_%M_KB' rocq compile -w -register-all $ROCQFLAGS -R $HROW HRow -R $OUT/decops DecOps -R $OUT/decx DecX -R $OUT/b1 HB1 $f.v > log/$f.log 2>&1; r=$?
    echo "h boxat: $f.v rc $r, $(tail -1 log/$f.log)"; [ $r = 0 ] || { sed 's/^/h boxat: /' log/$f.log | grep -v '^h boxat: TIME_' | tail -30 | cut -c1-300; echo "h boxat: end $(now), EXIT $r"; exit $r; }
  done
  echo "h boxat: compiled $(now)"
  gate boxat log/BoxCheckAtCheck.log BoxA_all "the 9 constants"; r=$?
  echo "h boxat: BoxCheckAt.vo $(m5 BoxCheckAt.vo); end $(now), EXIT $r"; exit $r;;
boxenc) # (B1): b1/BoxEnc.v (= b1/mkenc.py over b1/BoxT19.v) and b1/BoxCheckAtE.v over boxat's
  # HB1.BoxCheckAt in OUT/b1, then the assumptions of their constants: the STRICT check decides
  : "${ROCQFLAGS:?ROCQFLAGS: the -R/-Q/-I flags of the plugin, Bridge and PREV}"
  for f in BoxCheckAt.v BoxCheckAt.vo log/CheckBCheck.log log/BoxCheckAtCheck.log; do
    [ -f $OUT/b1/$f ] || { echo "h boxenc: no $OUT/b1/$f (the boxat stage's output); EXIT 1"; exit 1; }; done
  for f in CheckB.v BoxT19.v BoxTwins.v BoxCheckAt.v; do
    cmp -s $HD/b1/$f $OUT/b1/$f || { echo "h boxenc: $OUT/b1/$f is not b1/$f (rerun checkb, boxtw and boxat); EXIT 1"; exit 1; }; done
  [ $OUT/b1/BoxCheckAt.vo -nt $HROW/H1.vo ] || { echo "h boxenc: BoxCheckAt.vo is older than $HROW/H1.vo (rerun boxat); EXIT 1"; exit 1; }
  cd $OUT/b1 || exit 1
  python3 $HD/b1/mkenc.py $HD/b1/BoxT19.v BoxEnc.gen.v LeanCodegen_EmitC_Program_HeaderBoundary > log/mkenc.log 2>&1 \
    && cmp -s BoxEnc.gen.v $HD/b1/BoxEnc.v || { echo "h boxenc: b1/BoxEnc.v is not b1/mkenc.py's output over b1/BoxT19.v; EXIT 1"; exit 1; }
  echo "h boxenc: $(tail -1 log/mkenc.log)"; rm -f BoxEnc.gen.v
  cp $HD/b1/BoxEnc.v $HD/b1/BoxCheckAtE.v . || exit 1
  BE="$(sed -n 's/^\(Definition\|Fixpoint\|with\) \(B1E_[A-Za-z0-9_]*\|enc__[A-Za-z0-9_]*\) .*/\2/p' BoxEnc.v | tr '\n' ' ')"
  BE="$BE BoxE_lp64HeaderB BoxE_lp64HeaderB__R BoxE_lp64InlineClosureHeaderB BoxE_lp64InlineClosureHeaderB__R"
  n=$(echo $BE | wc -w)
  { echo "From HB1 Require Import BoxEnc BoxCheckAtE."; echo "Require HRow.H1."; echo "Definition BoxE_all : Logic.True :="
    for t in $BE; do echo "  let _ := @$t in"; done; echo "  Logic.I."; echo "Print Assumptions BoxE_all."; } > BoxCheckAtECheck.v
  echo "h boxenc: start $(now); BoxEnc.v $(m5 BoxEnc.v), BoxCheckAtE.v $(m5 BoxCheckAtE.v), BoxCheckAt.vo $(m5 BoxCheckAt.vo), $n constants"
  rm -f BoxEnc.vo* BoxEnc.glob BoxCheckAtE.vo* BoxCheckAtE.glob BoxCheckAtECheck.vo* BoxCheckAtECheck.glob
  for f in BoxEnc BoxCheckAtE BoxCheckAtECheck; do
    timeout -k 10 ${CT:-900} /usr/bin/time -f 'TIME_%e_s_MAXRSS_%M_KB' rocq compile -w -register-all $ROCQFLAGS -R $HROW HRow -R $OUT/decops DecOps -R $OUT/decx DecX -R $OUT/b1 HB1 $f.v > log/$f.log 2>&1; r=$?
    echo "h boxenc: $f.v rc $r, $(tail -1 log/$f.log)"; [ $r = 0 ] || { sed 's/^/h boxenc: /' log/$f.log | grep -v '^h boxenc: TIME_' | tail -30 | cut -c1-300; echo "h boxenc: end $(now), EXIT $r"; exit $r; }
  done
  echo "h boxenc: compiled $(now)"
  gate boxenc log/BoxCheckAtECheck.log BoxE_all "the $n constants"; r=$?
  echo "h boxenc: BoxEnc.vo $(m5 BoxEnc.vo), BoxCheckAtE.vo $(m5 BoxCheckAtE.vo); end $(now), EXIT $r"; exit $r;;
boxin) # (B1): b1/BoxEncI.v (= b1/mkenc.py --have HB1.BoxEnc over b1/BoxT19.v at Closing.Input) and
  # b1/BoxCheckAtI.v over boxenc's HB1.BoxEnc and HB1.BoxCheckAtE in OUT/b1, then the assumptions of their constants and of
  # the closed module's: the STRICT check decides
  : "${ROCQFLAGS:?ROCQFLAGS: the -R/-Q/-I flags of the plugin, Bridge and PREV}"
  for f in BoxEnc.v BoxEnc.vo BoxCheckAtE.v BoxCheckAtE.vo log/CheckBCheck.log log/BoxCheckAtECheck.log; do
    [ -f $OUT/b1/$f ] || { echo "h boxin: no $OUT/b1/$f (the boxenc stage's output); EXIT 1"; exit 1; }; done
  for f in CheckB.v BoxT19.v BoxTwins.v BoxCheckAt.v BoxEnc.v BoxCheckAtE.v; do
    cmp -s $HD/b1/$f $OUT/b1/$f || { echo "h boxin: $OUT/b1/$f is not b1/$f (rerun checkb, boxtw, boxat and boxenc); EXIT 1"; exit 1; }; done
  [ $OUT/b1/BoxCheckAtE.vo -nt $HROW/H1.vo ] || { echo "h boxin: BoxCheckAtE.vo is older than $HROW/H1.vo (rerun boxenc); EXIT 1"; exit 1; }
  cd $OUT/b1 || exit 1
  python3 $HD/b1/mkenc.py --have HB1.BoxEnc=$HD/b1/BoxEnc.v $HD/b1/BoxT19.v BoxEncI.gen.v LeanCodegen_EndToEnd_Closing_Input > log/mkencI.log 2>&1 \
    && cmp -s BoxEncI.gen.v $HD/b1/BoxEncI.v || { echo "h boxin: b1/BoxEncI.v is not b1/mkenc.py's output over b1/BoxT19.v; EXIT 1"; exit 1; }
  echo "h boxin: $(tail -1 log/mkencI.log)"; rm -f BoxEncI.gen.v
  cp $HD/b1/BoxEncI.v $HD/b1/BoxCheckAtI.v . || exit 1
  BI="$(sed -n 's/^\(Definition\|Fixpoint\|with\) \(B1E_[A-Za-z0-9_]*\|enc__[A-Za-z0-9_]*\) .*/\2/p' BoxEncI.v | tr '\n' ' ')"
  BI="$BI BoxI_optmap BoxI_inputE BoxI_inputB BoxI_inputB__R"
  for t in ScalarB decScalar UInt32B decUInt32 CertB decCert InputB decInput RouteB decRoute PInputB decPInput FnB decFn \
      inputB inputB__R routeB routeB__R routeCheckAtB routeCheckAtB__R progInB progInB__R identB identB__R fnB fnB__R; do
    BI="$BI BoxCheckI.B.T.$t"; done
  for t in checkAtB checkAtB__R checkAtB_sound targetB decTarget targetB__R targetB_sound checkB_sound entry_h_of_checkAtB; do
    BI="$BI BoxCheckI.B.C.$t"; done
  n=$(echo $BI | wc -w)
  { echo "From HB1 Require Import BoxEnc BoxEncI BoxCheckAtE BoxCheckAtI."; echo "Require HRow.H1."; echo "Definition BoxI_all : Logic.True :="
    for t in $BI; do echo "  let _ := @$t in"; done; echo "  Logic.I."; echo "Print Assumptions BoxI_all."; } > BoxCheckAtICheck.v
  echo "h boxin: start $(now); BoxEncI.v $(m5 BoxEncI.v), BoxCheckAtI.v $(m5 BoxCheckAtI.v), BoxEnc.vo $(m5 BoxEnc.vo), BoxCheckAtE.vo $(m5 BoxCheckAtE.vo), $n constants"
  rm -f BoxEncI.vo* BoxEncI.glob BoxCheckAtI.vo* BoxCheckAtI.glob BoxCheckAtICheck.vo* BoxCheckAtICheck.glob
  for f in BoxEncI BoxCheckAtI BoxCheckAtICheck; do
    timeout -k 10 ${CT:-900} /usr/bin/time -f 'TIME_%e_s_MAXRSS_%M_KB' rocq compile -w -register-all $ROCQFLAGS -R $HROW HRow -R $OUT/decops DecOps -R $OUT/decx DecX -R $OUT/b1 HB1 $f.v > log/$f.log 2>&1; r=$?
    echo "h boxin: $f.v rc $r, $(tail -1 log/$f.log)"; [ $r = 0 ] || { sed 's/^/h boxin: /' log/$f.log | grep -v '^h boxin: TIME_' | tail -30 | cut -c1-300; echo "h boxin: end $(now), EXIT $r"; exit $r; }
  done
  echo "h boxin: compiled $(now)"
  gate boxin log/BoxCheckAtICheck.log BoxI_all "the $n constants"; r=$?
  echo "h boxin: BoxEncI.vo $(m5 BoxEncI.vo), BoxCheckAtI.vo $(m5 BoxCheckAtI.vo); end $(now), EXIT $r"; exit $r;;
boxinj) # (B1): b1/BoxInj.v, BoxInjI.v, BoxInjC.v and BoxInjP.v (= b1/mkinj.py over b1/BoxT19.v), the
  # injectivity of the twins' decoders, over boxtw's HB1.BoxT19 in OUT/b1, then the assumptions of their theorems: the STRICT
  # check decides
  : "${ROCQFLAGS:?ROCQFLAGS: the -R/-Q/-I flags of the plugin, Bridge and PREV}"
  for f in Lit.vo BoxT19.v BoxT19.vo log/CheckBCheck.log log/BoxTwinsCheck.log; do
    [ -f $OUT/b1/$f ] || { echo "h boxinj: no $OUT/b1/$f (the boxtw stage's output); EXIT 1"; exit 1; }; done
  cmp -s $HD/b1/BoxT19.v $OUT/b1/BoxT19.v || { echo "h boxinj: $OUT/b1/BoxT19.v is not b1/BoxT19.v (rerun boxtw); EXIT 1"; exit 1; }
  [ $OUT/b1/BoxT19.vo -nt $HROW/H1.vo ] || { echo "h boxinj: BoxT19.vo is older than $HROW/H1.vo (rerun boxtw); EXIT 1"; exit 1; }
  cd $OUT/b1 || exit 1
  # each file with its mkinj.py roots; --have of the files before it
  J="BoxInj:LeanCodegen_EmitC_Program_HeaderBoundary BoxInjI:LeanCodegen_EndToEnd_Closing_Input"
  J="$J BoxInjC:LeanCodegen_EndToEnd_EntryCheck_Certificate,LeanCodegen_Runtime_Scalar,UInt32 BoxInjP:LeanCodegen_CompCert_V318_Clight_ProgramInput"
  have=; JF=
  for j in $J; do
    f=${j%%:*}; python3 $HD/b1/mkinj.py $have $HD/b1/BoxT19.v $f.gen.v $(echo ${j#*:} | tr , ' ') > log/mkinj-$f.log 2>&1 \
      && cmp -s $f.gen.v $HD/b1/$f.v || { echo "h boxinj: b1/$f.v is not b1/mkinj.py's output over b1/BoxT19.v; EXIT 1"; exit 1; }
    echo "h boxinj: $(tail -1 log/mkinj-$f.log)"; rm -f $f.gen.v; have="$have --have HB1.$f=$HD/b1/$f.v"; JF="$JF $f"
  done
  for f in $JF; do cp $HD/b1/$f.v . || exit 1; done
  BJ="$(cat $(for f in $JF; do echo $f.v; done) | sed -n 's/^\(Definition\|Fixpoint\|with\|Lemma\) \(B1I_[A-Za-z0-9_]*\|dec_inj__[A-Za-z0-9_]*\) .*/\2/p' | tr '\n' ' ')"
  n=$(echo $BJ | wc -w)
  { echo "From HB1 Require Import$JF."; echo "Require HRow.H1."; echo "Definition BoxJ_all : Logic.True :="
    for t in $BJ; do echo "  let _ := @$t in"; done; echo "  Logic.I."; echo "Print Assumptions BoxJ_all."; } > BoxInjCheck.v
  echo "h boxinj: start $(now); $(for f in $JF; do echo -n "$f.v $(m5 $f.v), "; done)BoxT19.vo $(m5 BoxT19.vo), $n constants"
  for f in $JF BoxInjCheck; do rm -f $f.vo* $f.glob; done
  for f in $JF BoxInjCheck; do
    timeout -k 10 ${CT:-900} /usr/bin/time -f 'TIME_%e_s_MAXRSS_%M_KB' rocq compile -w -register-all $ROCQFLAGS -R $HROW HRow -R $OUT/decops DecOps -R $OUT/decx DecX -R $OUT/b1 HB1 $f.v > log/$f.log 2>&1; r=$?
    echo "h boxinj: $f.v rc $r, $(tail -1 log/$f.log)"; [ $r = 0 ] || { sed 's/^/h boxinj: /' log/$f.log | grep -v '^h boxinj: TIME_' | tail -30 | cut -c1-300; echo "h boxinj: end $(now), EXIT $r"; exit $r; }
  done
  echo "h boxinj: compiled $(now)"
  gate boxinj log/BoxInjCheck.log BoxJ_all "the $n constants"; r=$?
  echo "h boxinj: BoxInjP.vo $(m5 BoxInjP.vo); end $(now), EXIT $r"; exit $r;;
boxrow) # (B1): b1/BoxEncC.v and b1/BoxEncP.v (= b1/mkenc.py over b1/BoxT19.v) and
  # params/release/ReleaseH_Certify5_identity.v over boxin's and boxinj's outputs in OUT/b1, then the assumptions of their
  # constants: the STRICT check decides
  : "${ROCQFLAGS:?ROCQFLAGS: the -R/-Q/-I flags of the plugin, Bridge and PREV}"
  for f in BoxEncI.v BoxEncI.vo BoxCheckAtI.v BoxCheckAtI.vo BoxInjP.v BoxInjP.vo log/CheckBCheck.log log/BoxCheckAtICheck.log log/BoxInjCheck.log; do
    [ -f $OUT/b1/$f ] || { echo "h boxrow: no $OUT/b1/$f (the boxin and boxinj stages' output); EXIT 1"; exit 1; }; done
  for f in CheckB.v BoxT19.v BoxTwins.v BoxCheckAt.v BoxEnc.v BoxCheckAtE.v BoxEncI.v BoxCheckAtI.v BoxInj.v BoxInjI.v BoxInjC.v BoxInjP.v; do
    cmp -s $HD/b1/$f $OUT/b1/$f || { echo "h boxrow: $OUT/b1/$f is not b1/$f (rerun checkb, boxtw, boxat, boxenc, boxin and boxinj); EXIT 1"; exit 1; }; done
  for f in BoxCheckAtI.vo BoxInjP.vo; do
    [ $OUT/b1/$f -nt $HROW/H1.vo ] || { echo "h boxrow: $f is older than $HROW/H1.vo (rerun boxin and boxinj); EXIT 1"; exit 1; }; done
  cd $OUT/b1 || exit 1
  REL=$ROOT/audit/bridge/certify/params/release/ReleaseH_Certify5_identity.v; F=ReleaseH_Certify5_identity
  python3 $HD/b1/mkenc.py --have HB1.BoxEnc=$HD/b1/BoxEnc.v --have HB1.BoxEncI=$HD/b1/BoxEncI.v $HD/b1/BoxT19.v BoxEncC.gen.v \
      LeanCodegen_EndToEnd_EntryCheck_Certificate LeanCodegen_Runtime_Scalar UInt32 > log/mkencC.log 2>&1 \
    && cmp -s BoxEncC.gen.v $HD/b1/BoxEncC.v || { echo "h boxrow: b1/BoxEncC.v is not b1/mkenc.py's output over b1/BoxT19.v; EXIT 1"; exit 1; }
  python3 $HD/b1/mkenc.py --have HB1.BoxEnc=$HD/b1/BoxEnc.v --have HB1.BoxEncI=$HD/b1/BoxEncI.v --have HB1.BoxEncC=$HD/b1/BoxEncC.v \
      $HD/b1/BoxT19.v BoxEncP.gen.v LeanCodegen_CompCert_V318_Clight_ProgramInput > log/mkencP.log 2>&1 \
    && cmp -s BoxEncP.gen.v $HD/b1/BoxEncP.v || { echo "h boxrow: b1/BoxEncP.v is not b1/mkenc.py's output over b1/BoxT19.v; EXIT 1"; exit 1; }
  echo "h boxrow: C: $(tail -1 log/mkencC.log); P: $(tail -1 log/mkencP.log)"; rm -f BoxEncC.gen.v BoxEncP.gen.v
  cp $HD/b1/BoxEncC.v $HD/b1/BoxEncP.v $REL . || exit 1
  BR="$(cat BoxEncC.v BoxEncP.v | sed -n 's/^\(Definition\|Fixpoint\|with\) \(B1E_[A-Za-z0-9_]*\|enc__[A-Za-z0-9_]*\) .*/\2/p' | tr '\n' ' ')"
  BR="$BR $(sed -n 's/^\(Definition\|Fixpoint\|Lemma\|Theorem\) \(RowH_[A-Za-z0-9_]*\|h_Certify5_identity_of_[a-zA-Z]*\)\b.*/\2/p' $F.v | tr '\n' ' ')"
  n=$(echo $BR | wc -w)
  { echo "From HB1 Require Import BoxEncC BoxEncP $F."; echo "Require HRow.H1."; echo "Definition BoxR_all : Logic.True :="
    for t in $BR; do echo "  let _ := @$t in"; done; echo "  Logic.I."; echo "Print Assumptions BoxR_all."; } > BoxRowCheck.v
  echo "h boxrow: start $(now); BoxEncC.v $(m5 BoxEncC.v), BoxEncP.v $(m5 BoxEncP.v), $F.v $(m5 $F.v), BoxCheckAtI.vo $(m5 BoxCheckAtI.vo), BoxInjP.vo $(m5 BoxInjP.vo), $n constants"
  for f in BoxEncC BoxEncP $F BoxRowCheck; do rm -f $f.vo* $f.glob; done
  for f in BoxEncC BoxEncP $F BoxRowCheck; do
    timeout -k 10 ${CT:-900} /usr/bin/time -f 'TIME_%e_s_MAXRSS_%M_KB' rocq compile -w -register-all $ROCQFLAGS -R $HROW HRow -R $OUT/decops DecOps -R $OUT/decx DecX -R $OUT/b1 HB1 $f.v > log/$f.log 2>&1; r=$?
    echo "h boxrow: $f.v rc $r, $(tail -1 log/$f.log)"; [ $r = 0 ] || { sed 's/^/h boxrow: /' log/$f.log | grep -v '^h boxrow: TIME_' | tail -30 | cut -c1-300; echo "h boxrow: end $(now), EXIT $r"; exit $r; }
  done
  echo "h boxrow: compiled $(now)"
  # the row file's own two Print Assumptions (h_Certify5_identity_of_checkAtB, h_Certify5_identity_of_decoded)
  grep -v '^TIME_\|^File \|^Warning: Use of "Notation"' log/$F.log | sed 's/^/h boxrow: '$F': /' | head -150
  gate boxrow log/BoxRowCheck.log BoxR_all "the $n constants"; r=$?
  echo "h boxrow: $F.vo $(m5 $F.vo); end $(now), EXIT $r"; exit $r;;
boxpt) # (B1, H2): b1/BoxPT.v (= b1/mkpt.py over b1/BoxEnc.v and b1/BoxEncP.v), pT, a closed twin of the
  # row's program input with its literal 18446744073709551615 in binary, HpT (dec pT = Entry_input E), PT_encP_eq_pT
  # (the encoders' image RowH_pB is pT) and the non-vacuity check PT_leaf_pT, over boxinj's and boxrow's outputs in
  # OUT/b1, then the assumptions of its constants: the STRICT check decides
  : "${ROCQFLAGS:?ROCQFLAGS: the -R/-Q/-I flags of the plugin, Bridge and PREV}"
  for f in BoxEncP.v BoxEncP.vo BoxInjP.v BoxInjP.vo log/CheckBCheck.log; do
    [ -f $OUT/b1/$f ] || { echo "h boxpt: no $OUT/b1/$f (the boxinj and boxrow stages' output); EXIT 1"; exit 1; }; done
  for f in BoxT19.v BoxEnc.v BoxEncI.v BoxEncC.v BoxEncP.v BoxInjP.v; do
    cmp -s $HD/b1/$f $OUT/b1/$f || { echo "h boxpt: $OUT/b1/$f is not b1/$f (rerun boxtw, boxenc, boxin, boxinj and boxrow); EXIT 1"; exit 1; }; done
  for f in BoxEncP.vo BoxInjP.vo; do
    [ $OUT/b1/$f -nt $HROW/H1.vo ] || { echo "h boxpt: $f is older than $HROW/H1.vo (rerun boxinj and boxrow); EXIT 1"; exit 1; }; done
  for f in OpsNat OpsDiv; do
    [ -f $OUT/decops/$f.vo ] || { echo "h boxpt: no $OUT/decops/$f.vo (the boxtw stage's output); EXIT 1"; exit 1; }; done
  cd $OUT/b1 || exit 1
  python3 $HD/b1/mkpt.py $HD/b1 BoxPT.gen.v > log/mkpt.log 2>&1 \
    && cmp -s BoxPT.gen.v $HD/b1/BoxPT.v || { echo "h boxpt: b1/BoxPT.v is not b1/mkpt.py's output over b1/BoxEnc.v and b1/BoxEncP.v; EXIT 1"; exit 1; }
  echo "h boxpt: $(tail -1 log/mkpt.log)"; rm -f BoxPT.gen.v; cp $HD/b1/BoxPT.v . || exit 1
  BP="$(sed -n 's/^\(Definition\|Fixpoint\|Lemma\) \(PT_[A-Za-z0-9_]*\|pT\|HpT\)\b.*/\2/p' BoxPT.v | tr '\n' ' ')"
  n=$(echo $BP | wc -w)
  { echo "From HB1 Require Import BoxPT."; echo "Require HRow.H1."; echo "Definition BoxP_all : Logic.True :="
    for t in $BP; do echo "  let _ := @$t in"; done; echo "  Logic.I."; echo "Print Assumptions BoxP_all."; } > BoxPTCheck.v
  echo "h boxpt: start $(now); BoxPT.v $(m5 BoxPT.v), BoxEncP.vo $(m5 BoxEncP.vo), BoxInjP.vo $(m5 BoxInjP.vo), $n constants"
  for f in BoxPT BoxPTCheck; do rm -f $f.vo* $f.glob; done
  for f in BoxPT BoxPTCheck; do
    timeout -k 10 ${CT:-900} /usr/bin/time -f 'TIME_%e_s_MAXRSS_%M_KB' rocq compile -w -register-all $ROCQFLAGS -R $HROW HRow -R $OUT/decops DecOps -R $OUT/decx DecX -R $OUT/b1 HB1 $f.v > log/$f.log 2>&1; r=$?
    echo "h boxpt: $f.v rc $r, $(tail -1 log/$f.log)"; [ $r = 0 ] || { sed 's/^/h boxpt: /' log/$f.log | grep -v '^h boxpt: TIME_' | tail -30 | cut -c1-300; echo "h boxpt: end $(now), EXIT $r"; exit $r; }
  done
  echo "h boxpt: compiled $(now)"
  # the file's own lines: its Time lines, MARK lines and the three Print Assumptions (HpT, PT_encP_eq_pT, PT_leaf_pT)
  grep -v '^TIME_\|^File \|^Warning: Use of "Notation"' log/BoxPT.log | sed 's/^/h boxpt: BoxPT: /' | head -80 | cut -c1-300
  gate boxpt log/BoxPTCheck.log BoxP_all "the $n constants"; r=$?
  echo "h boxpt: BoxPT.vo $(m5 BoxPT.vo); end $(now), EXIT $r"; exit $r;;
recheck) # The STRICT checks (and the RELATIVE reports) of the assumption logs the stages saved in
  # OUT, without compiling: run.sh recheck [STAGE...] (default: lit checkb boxtw boxat boxenc boxin boxinj boxrow;
  # boxpt and rocq too when named), each stage's verdict on its saved log; EXIT 3 if any fails (a missing log fails)
  cd $OUT/b1 2>/dev/null || { echo "h recheck: no $OUT/b1; EXIT 1"; exit 1; }
  shift; SS=${*:-lit checkb boxtw boxat boxenc boxin boxinj boxrow}; r=0; v=
  echo "h recheck: start $(now); OUT $OUT; stages $SS; trusted-assumptions.txt $(m5 $ROOT/audit/bridge/compose/trusted-assumptions.txt)"
  for st in $SS; do
    case $st in
      lit) strict lit log/LitCheck.log $(echo $LT | wc -w) $(litk);;
      checkb) strict checkb log/CheckBCheck.log 2 0 CheckB_all 1 BridgeH_check_of_checkAt;;
      rocq) strict rocq $OUT/rocq/log/H2.log 1 0 h_Certify5_identity;;
      boxtw) gate boxtw log/BoxTwinsCheck.log BoxT_all "the saved log";;
      boxat) gate boxat log/BoxCheckAtCheck.log BoxA_all "the saved log";;
      boxenc) gate boxenc log/BoxCheckAtECheck.log BoxE_all "the saved log";;
      boxin) gate boxin log/BoxCheckAtICheck.log BoxI_all "the saved log";;
      boxinj) gate boxinj log/BoxInjCheck.log BoxJ_all "the saved log";;
      boxrow) gate boxrow log/BoxRowCheck.log BoxR_all "the saved log";;
      boxpt) gate boxpt log/BoxPTCheck.log BoxP_all "the saved log";;
      *) echo "h recheck: no stage $st"; false;;
    esac && v="$v $st:passed" || { v="$v $st:FAILED"; r=3; }
  done
  echo "h recheck: STRICT verdicts:$v; end $(now), EXIT $r"; exit $r;;
stricttest) # The negative and positive cases of strict() and gate() on fixed logs (in OUT/stricttest),
  # against the committed audit/bridge/compose/trusted-assumptions.txt: each case must give its expected exit code
  mkdir -p $OUT/stricttest/log && cd $OUT/stricttest || exit 1
  F=$OUT/stricttest; ok=0; n=0
  LISTED='Axioms:
Lean.eq relies on definitional UIP.
ImportStep.WellFounded_intro relies on an unsafe
  hierarchy.
ImportStep.Acc
  relies on an unsafe hierarchy.
ImportStep.propext : forall a b : SProp, Iff a b -> Lean.eq a b
ImportStep.Quot_sound :
  forall (_UU03b1_ : Type) (r : _UU03b1_ -> _UU03b1_ -> SProp)
    (a b : _UU03b1_),
  r a b -> Lean.eq (Lean.Quot.mk r a) (Lean.Quot.mk r b)'
  printf 'Closed under the global context\nTIME_1.00_s_MAXRSS_100_KB\n' > closed.log
  printf '%s\nTIME_1.00_s_MAXRSS_100_KB\n' "$LISTED" > listed.log
  printf 'File "./X.v", line 3, characters 0-5:\nError: The reference foo was not found\nCommand exited with non-zero status 1\nTIME_1.00_s_MAXRSS_100_KB\n' > noblock.log
  printf 'Closed under the global context\nClosed under the global context\n' > twoblocks.log
  printf '%s\nmy_axiom : False\n' "$LISTED" > axiom.log
  printf '%s\nStd_Total_mk relies on an unsafe hierarchy.\n' "$LISTED" > flag.log
  printf 'Axioms:\npropext : forall a b : SProp, Iff a b -> Lean.eq a b\n' > short.log
  printf 'Axioms:\nLean.eq relies on an unsafe hierarchy.\n' > kind.log
  printf '%s\nsomething Rocq did not print as an entry\n' "$LISTED" > unread.log
  printf 'Warning: a stray line\nClosed under the global context\n' > stray.log
  printf 'Axioms:\nTIME_1.00_s_MAXRSS_100_KB\n' > empty.log
  printf '%s\n' "$LISTED" | sed 's/^/2026-11-26T05:00:00.000Z /' > stamped.log
  printf '%s\nStd_Total_mk relies on an unsafe hierarchy.\n' "$LISTED" | sed 's/^/05:00:00.000Z /' > stampedflag.log
  { printf '%s\n' "$LISTED"; printf 'Axioms:\nStd_Total_mk relies on an unsafe hierarchy.\n'; } > second.log
  printf 'Closed under the global context\nClosed under the global context\n' > log/CheckBCheck.log
  t() { # t CASE WANT CMD...: the case passes iff CMD exits WANT
    local c=$1 w=$2; shift 2; n=$((n + 1)); "$@" > $F/$c.out 2>&1; local g=$?
    sed "s/^/h stricttest $c: | /" $F/$c.out | cut -c1-260
    if [ $g = $w ]; then ok=$((ok + 1)); echo "h stricttest $c: PASS (exit $g)"; else echo "h stricttest $c: FAIL (exit $g, wanted $w)"; fi; }
  t closed 0 strict t closed.log 1 0 X
  t listed 0 strict t listed.log 1 0 X
  t nolog 1 strict t no-such.log 1 0 X
  t noblock 1 strict t noblock.log 1 0 X
  t twoblocks 1 strict t twoblocks.log 1 0 X
  t missing-k 1 strict t closed.log 1 1 X
  t axiom 1 strict t axiom.log 1 0 X
  t flag 1 strict t flag.log 1 0 X
  t short 1 strict t short.log 1 0 X
  t kind 1 strict t kind.log 1 0 X
  t unread 1 strict t unread.log 1 0 X
  t stray 1 strict t stray.log 1 0 X
  t empty 1 strict t empty.log 1 0 X
  t stamped 0 strict t stamped.log 1 0 X
  t stampedflag 1 strict t stampedflag.log 1 0 X
  t second-0 1 strict t second.log 2 0 X 1 Y
  t second-k0 0 strict t second.log 2 0 X
  t gate-pass 0 gate t listed.log X "a fixture"
  t gate-flag 3 gate t flag.log X "a fixture"
  t gate-noblock 3 gate t noblock.log X "a fixture"
  [ $ok = $n ] && { echo "h stricttest: ok ($ok of $n)"; exit 0; } || { echo "h stricttest: FAILED ($ok of $n)"; exit 1; };;
selftest) # One declaration from 23:59:50Z to 00:00:10Z, in dated and in undated stamps
  mkdir -p $OUT/selftest; ok=0
  for f in dated undated; do
    if [ $f = dated ]; then a=2026-11-24T23:59:50.000Z; b=2026-11-25T00:00:10.000Z; else a=23:59:50.000Z; b=00:00:10.000Z; fi
    printf '%s line 7: BridgeH.selftest\n%s Done!\n' $a $b > $OUT/selftest/$f.log
    r=$(report $OUT/selftest/$f.log | head -1); echo "h selftest $f: $r"
    case "$r" in *", 20.0 s to the end of its import;"*) ok=$((ok + 1));; esac
  done
  [ $ok = 2 ] && { echo "h selftest: ok (2 of 2)"; exit 0; } || { echo "h selftest: FAILED ($ok of 2)"; exit 1; };;
*) echo "usage: OUT=... run.sh lean|piece|rocq|report|lit|checkb|boxtw|boxat|boxenc|boxin|boxinj|boxrow|boxpt|recheck|stricttest|selftest (README.md)"; exit 2;;
esac
