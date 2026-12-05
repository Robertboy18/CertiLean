#!/usr/bin/env python3
# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Authors: Robert Joseph George
"""rowgen.py: the per-row Rocq files of Make(Row) (the row
endpoint and the compilation equation in proof form) from ONE set of templates, rowgen/<T>.v.in, and
ONE table of each row's recorded Parameters, rowgen/rows.txt, instead of copies by hand.

  rowgen.py gen M OUTDIR [--rec REC]   write OUTDIR/<T>_M.v for every template T, at the table's line
                                       of row M (with --rec, at the line that REC gives instead)
  rowgen.py line M REC                 print the table line of row M that the record REC gives
  rowgen.py check-rec M REC            exit 1 unless the table's line of M is the one REC gives
  rowgen.py check [ROWSDIR]            regenerate every row of the table and compare, byte for byte,
                                       with ROWSDIR/<T>_M.v (default rows/); exit 1 at any difference,
                                       a missing file or a .v file of ROWSDIR that no row of
                                       the table generates
  rowgen.py at M OUTDIR TAG FUNCTOR LOGICAL
                                       the compilation equation of row M at the Make(Row) instance
                                       FUNCTOR(Row).M (FUNCTOR a dotted functor path whose library is
                                       its prefix, Row = Endpoint_M.Row): OUTDIR/Row<TAG>At_M.v (the
                                       instance, Row<TAG>) and, from each RowC<S> template,
                                       Row<TAG><S>_M.v with Row<TAG> for Endpoint_M.RowC, required
                                       from the logical root LOGICAL (where OUTDIR is compiled);
                                       Row<TAG>Clight_M.v ends at [clight_asm_eq]
  rowgen.py release M OUTDIR           write OUTDIR/ReleaseRow_M.v from rowgen/release/ReleaseRow.v.in:
                                       the release application of the certify row M at Make(Row)
                                       (the instance ReleaseAt Endpoint_M.Row
                                       Endpoint_M.RowAB of ReleaseMake.v's ReleaseAt), at the row's line of audit/bridge/certify/entries.txt
                                       (the row whose Lean Entry constant is BridgeCertifyEntry.M, the
                                       names of release.py's row_ids)
  rowgen.py release-check [DIR]        regenerate ReleaseRow_M.v at every row M of certify's table
                                       audit/bridge/certify/entries.txt (every row of
                                       it, in its order) and compare, byte for byte, with
                                       DIR/ReleaseRow_M.v (default release/); exit 1 at any difference,
                                       a missing file, a ReleaseRow_*.v of DIR that is no row's or a row
                                       of entries.txt without its recorded line of rowgen/rows.txt; and
                                       the same for DIR/Witness.v, rowgen.py witness's text, and for
                                       DIR/ReleaseBox_M.v at every row M with an entry
                                       certificate (render_box; of either form), with
                                       the ReleaseBox_*.v of no such row as extra, and for
                                       DIR/BoxProbe.lean (render_box_probe)
  rowgen.py witness [DIR]              write DIR/Witness.v (default release/), ONE file over every row
                                       of certify's table: at
                                       each row M four Checks at their types written out, the row's
                                       theorem ReleaseRow_M's <tag>_release_row (asm13's behaviour, from
                                       the row's instance ReleaseRow_M.RA of ReleaseMake.ReleaseAt),
                                       link 2 at the row (RA.link2_at), its equation,
                                       RowC.Compiler.transf_clight_program E = OK asm13 (RowCClight_M's
                                       clight_asm_eq at c4.sh's E), and the row's composed
                                       theorem <tag>_release_checked (ReleaseAt's release_checked with
                                       link 3, the row's Box, as its premises); CompCert's own equation
                                       is OPEN
  rowgen.py rows [--artifact]          print the rows of certify's table
                                       audit/bridge/certify/entries.txt (release.py's read_table, in
                                       its order), the rows check-c4link.sh links and proves; exit 1
                                       when one has no recorded line in rowgen/rows.txt.  With
                                       --artifact, then the rows of rowgen/rows.txt that are no
                                       certify row (WrapOf), the rows artifact.sh checks
  rowgen.py regen DIR                  write EVERY generated file of the
                                       params directory into DIR/rows/, DIR/release/ and DIR/at/:
                                       rows/<T>_M.v at every line M of rowgen/rows.txt (gen),
                                       release/ReleaseRow_M.v at every row M of certify's table and
                                       release/Witness.v over them (release, witness),
                                       release/ReleaseBox_M.v at every row M of certify's table whose
                                       entry certificate ../entry/LeanCodegenEntryCertificate/<F>.lean
                                       exists (box; F the row's function, '.' as _2e_, made
                                       case-safe by tag_of; from
                                       rowgen/release/ReleaseBox.v.in in the fragment form and
                                       from rowgen/release/ReleaseBoxCalls.v.in in the calls
                                       form) and release/BoxProbe.lean, the Lean side of
                                       their ONE export (box-export.sh), and the files of
                                       AT_INSTANCES (at; check-at.sh's WrapOf instance).  DIR = this
                                       params directory regenerates them in place: a new certify row
                                       is its line of entries.txt (certify's) and ONE line of
                                       rowgen/rows.txt (`line M REC`), then `regen`
  rowgen.py regen-check [--work WORK] [DIR]
                                       regen into WORK (default a new temporary directory, under
                                       $TMPDIR) and `diff -r` it with DIR/rows, DIR/release and DIR/at
                                       (default this params directory) but the hand-written files
                                       HAND (release/ReleaseMake.v, release/ReleaseH_Certify5_identity.v,
                                       at/WrapOfRow.v, at/WrapOfRowC.v);
                                       prints the number of diff lines, exit 1 unless it is 0 (a
                                       changed, missing or extra file is a diff line)
  rowgen.py cert-dir                   print the directory of the
                                       current set's certificate files LeanCodegenEntryCertificate/
                                       (../entry at the certify set; at a set whose files are in the
                                       repository, its `repo` directory, after set_certs_check); exit 1
                                       at a set whose files are not in the repository
  rowgen.py attempt-record JOB LOG DECLARED
                                       print the record line of
                                       rowgen/<S>/attempts/attempts.txt for job JOB's Rocq compile of
                                       a set's export (box-export.sh step 4): LOG its log,
                                       DECLARED the export's log/declared.txt (see ATTEMPTS)
  rowgen.py box-rows                   print, one line per row of the
                                       current set's table, `M FILE FORM` for a row with an entry
                                       certificate (FILE its name, no .lean, under cert-dir's
                                       LeanCodegenEntryCertificate/, ../entry's at the certify set;
                                       FORM `fragment` or `calls`: see cert_form; every
                                       such row is a box row) and `M none` for a row without one;
                                       box-export.sh's (the certify set's) and check-c4link.sh's list
Environment: ROWGEN_TABLE replaces rowgen/rows.txt and ROWGEN_ENTRIES certify's table
audit/bridge/certify/entries.txt (another tree's table, e.g. a t4 quarter's clone; the generated
text does not name the file it was read from).  ROWGEN_SOURCE replaces set t4's source
../measure/t4.txt (a test's changed copy).  ROWGEN_SET_CERTS replaces the directory that
holds LeanCodegenEntryCertificate/ at a set whose certificate files are in the repository (as
BOX_CERT_DIR does; a test's changed copy).  ROWGEN_ATTEMPTS replaces the directory
rowgen/<S>/attempts of a set's Rocq compile attempts (a test's changed copy).

ROW SETS: the rows are those
of certify's table and those of each further set of SETS, ONE generator and ONE set of templates for
all.  A t4 set is the rows of one quarter of the t4 measurement (measure/t4.txt) that it composed
and that have an entry certificate: set `t4` the quarter t4q2 (tree 5c583dcbd), set `t4q1`
the quarter t4q1 (tree 99e7f464c); set S has its row table rowgen/S/entries.txt (certify's
format, each line the quarter's clone's) and its recorded lines rowgen/S/rows.txt, its files
params/S/rows/ and params/S/release/ (ReleaseRow_M.v and Witness.v; ReleaseMake.v is release/'s, the
one theorem of every set).  A set's text is the certify set's but for its substitutions (t4_subst:
its file and table names), each of which must apply; a row of rowgen/S/entries.txt that
measure/t4.txt does not give, in the set's quarter, as composed (yes), c4 ok, c5 covered, frontend ok,
release application checked, at its tag and function, with an entry certificate, stops the
generator.  A row has an entry certificate when its quarter's line "entry certificates (job ...): N of
K, X, Y and Z not in the fragment" does not list it, or when measure/t4-entry.txt (the per-row
file; ROWGEN_SOURCE_ENTRY replaces it) has the row's quarter and function with both
consumers at exit 0 and 0 errors.  `regen DIR` writes every set (the certify set into DIR/rows,
DIR/release, DIR/at, set S into DIR/S/rows and DIR/S/release) and `regen-check` compares every set.
With ROWGEN_SET=S every other command reads set S's tables and directories (e.g. `ROWGEN_SET=t4
rowgen.py rows`), and `regen`/`regen-check` cover set S alone.  regen-check also notes the rows of
measure/t4.txt that qualify in a quarter with no set.  params/check-t4.sh checks a t4 set's files
(ROWGEN_SET, default t4) in Rocq and by artifact.sh (an overlay of params/ whose rows/ and release/
are the set's), at its quarter's compilation.  A set has Box
files too, from the same templates: S/release/ReleaseBox_M.v at every row (each row of a set has an
entry certificate; its form is the records', set_form) and S/release/BoxProbe.lean, the set's own
probe, separate from the certify set's release/BoxProbe.lean (whose text and closure do not change);
their header texts are the set's by t4_box_subst.  box-export.sh reads ../entry's certificate files
for the certify set's probe, over compose's certify step, and, with BOX_SET=S, a
directory of set S's certificate files (BOX_CERT_DIR) for S's probe, over its quarter's step at its
quarter's library (BOX_LEAN_PATH).  Set t4's certificate files are not in the repository
(measure/t4.txt and measure/t4-entry.txt record their job and sha256).  Set t4q1's are (the
set's `repo`): audit/bridge/certify/t4/t4q1/LeanCodegenEntryCertificate/
<F>.lean, which commit 3c807a421 restored by measure/t4entry.py regen, at the
run's tree 99e7f464c, from the sha256 that measure/t4-entry.txt records for run t4q1-entry.  At such a
set every command that reads its Box rows (regen, regen-check, release-check, box-rows) first checks
that the directory holds the file of every row of the set and no file that is not the entry
certificate of a line of the set's run, each with the entry certificate sha256 that
measure/t4-entry.txt records for it in that run (set_certs_check, by measure/t4entry.py's
table reader), then reads each file's form (its import, which must be set_form's) and its
certificate's name (cert_names), as at the certify set; `rowgen.py cert-dir` prints the directory (box-export.sh's
default BOX_CERT_DIR at the set).  Restoring the files validates nothing against the current
pipeline: they are certify's output at the quarter's tree, not this tree's.

REC is the record of run-row.sh (WORK/rec.txt, lib/Recordparams.ml's lines; record-params.py
parses it).  A table line is `M win64 debug flags symbols switch ifconv enum regalloc`: Archi.win64's
and Compopts.debug's recorded answers, the Compopts switches the record shows read (in Endpoint.v's
order of [flag]), the idents of the recorded symbol_is_relocatable calls (ascending), and the
numbers of recorded calls of compile_switch, if_conversion_heuristic, enumerate_aux and regalloc.
The templates are written for win64 = false (EndpointProof's [asm_step_bridge_at_false]), debug =
false (prefix 11 is prefix 10: Debugvar off), debug read (BridgeRow's [debug_of_agree]) and no
if_conversion_heuristic call (Row's [if_conversion_heuristic] is [false] and q_ifconv is []): gen
refuses another row.  Placeholders: @M@ the row's module name (its program is @M@Wrap.prog), @GEN@
a marker line (empty at the template row Certify2_classify, whose files the templates were made
from, so that check compares them byte for byte), @QDOC@ @QFLAGS@ @QSYMBOL@ the q_row comment and
lists of Endpoint_M.v."""
import hashlib, os, re, sys, textwrap

HERE = os.path.dirname(os.path.abspath(__file__))
TDIR = os.path.join(HERE, "rowgen")
# the row sets (see the usage): row table, recorded table, files' directory under params/, the
# substitutions of the set's text, the Box files, the quarter of measure/t4.txt, the source of its rows


def t4_subst(d):
    """The substitutions of the certify set's text for the t4 set whose directory is d."""
    return [
        ("audit/bridge/certify/params/rows/", f"audit/bridge/certify/params/{d}/rows/"),
        (" (rowgen/rows.txt) from\n", f" (rowgen/{d}/rows.txt) from\n"),
        ("release application (release/ReleaseRow_", f"release application ({d}/release/ReleaseRow_"),
        ("audit/bridge/certify/params/release/ReleaseRow_", f"audit/bridge/certify/params/{d}/release/ReleaseRow_"),
        ("of rowgen/rows.txt and its line of the certify\n   table audit/bridge/certify/entries.txt (",
         f"of rowgen/{d}/rows.txt and its line of the {d}\n   table rowgen/{d}/entries.txt ("),
        ("(link 3, the row's Box, OPEN at every row):", f"(link 3, the row's Box, OPEN at every {d} row):"),
        ("audit/bridge/certify/params/release/Witness.v", f"audit/bridge/certify/params/{d}/release/Witness.v"),
        ("rowgen.py witness from\n   certify's table audit/bridge/certify/entries.txt (every row of it, "
         "in its order) and\n   each row's recorded line of rowgen/rows.txt,",
         f"rowgen.py regen from\n   the {d} table rowgen/{d}/entries.txt (rowgen.py's row set {d}, the rows of measure/t4.txt) "
         f"and\n   each row's recorded line of rowgen/{d}/rows.txt,"),
        ("ReleaseRow_M.<tag>_release_row (params/release/ReleaseRow_M.v)",
         f"ReleaseRow_M.<tag>_release_row (params/{d}/release/ReleaseRow_M.v)"),
        ("OPEN (at every row: the import of check_sound's closure does not pass yet)", f"OPEN (at every {d} row)"),
    ]


T4_SOURCE = os.environ.get("ROWGEN_SOURCE") or os.path.normpath(os.path.join(HERE, "..", "measure", "t4.txt"))
T4_ENTRY = os.environ.get("ROWGEN_SOURCE_ENTRY") or os.path.normpath(os.path.join(HERE, "..", "measure", "t4-entry.txt"))


# ATTEMPTS: the Rocq compile attempts of a set's export
# (box-export.sh step 4 over a BoxImport.v of steps 1-3), so that a Box file's compile status says
# whether that import was tried and where it stopped, from the attempt's own log, not from a hand
# sentence.  rowgen/<S>/attempts/ holds a copy of each attempt's log and
# attempts.txt, one record line per attempt (`rowgen.py attempt-record JOB LOG DECLARED` prints it):
# tab-separated key=value fields job, log (the copy's name), log_sha256, origin (the log's path when it
# was copied, relative to the repository root), boximport (the sha256 of the export's BoxImport.v that the log names), declared_sha256
# and declared (the sha256 and length of that export's log/declared.txt, the delta's declarations in
# import order), and pos:<name>=<n> for the import's stopping constant and every check and soundness
# theorem of ATTEMPT_CHECKS that declared.txt lists (its line number there), and certificates=<a>-<b>:<k>
# (the first and last line and the number of the rows' certificate constants).  read_attempts checks
# each copy's sha256 and each log against its record; attempt_text classifies an attempt that stopped
# before every soundness theorem as "failed before check_sound", one that stopped later as stopped
# after it, and refuses a log that passed (a passed import is boxc.sh's business, not a status text)
# or whose stop it cannot read.  A set with no record says no Rocq compile of its export was tried.
ATTEMPT_CHECKS = ("BridgeGeneralEntry.Entry.check", "BridgeGeneralEntry.Entry.check_sound",
                  "LeanCodegen.EndToEnd.EntryCheck.Calls.check", "LeanCodegen.EndToEnd.EntryCheck.Calls.check_sound")
ATTEMPT_KEYS = ("job", "log", "log_sha256", "origin", "boximport", "declared_sha256", "declared", "certificates")
ATTEMPT_LOG = {  # the facts of a step-4 log (the form of t4q1imp.log): key -> (pattern, group)
    "boximport": r"BoxImport\.v sha256 ([0-9a-f]{16})",
    "step": r"ImportStep\.vo md5 ([0-9a-f]{12})",
    "line_timeout": r"BOX_LINE_TIMEOUT (\d+)",
    "file_line": r'^File "\./BoxImport\.v", line (\d+), characters',
    "delta_line": r"^Error at line (\d+) \(for [^)]+\)",
    "const": r"^Error at line \d+ \(for ([^)]+)\)",
    "reason": r"^Error at line \d+ \(for [^)]+\).*\n(\S.*)$",
    "secs": r"last timed sentence: .* ([0-9.]+) secs",
    "pa": r"Print Assumptions outputs: (\d+)",
    "step_exit": r"step 4 exit (\d+)",
}


def attempts_dir(d):
    """The directory of set d's attempt records (ATTEMPTS; ROWGEN_ATTEMPTS replaces it)."""
    return os.environ.get("ROWGEN_ATTEMPTS") or os.path.join(TDIR, d, "attempts")


def parse_attempt_log(path):
    """The facts of the step-4 log at path (ATTEMPT_LOG, each its first match; exit the last line's code),
    or exit naming the fact it lacks."""
    text = open(path, encoding="utf-8").read()
    last = [ln for ln in text.splitlines() if ln.strip()][-1:]
    m = re.fullmatch(r"EXIT (\d+)", last[0]) if last else None
    if not m:
        sys.exit(f"rowgen: attempt log {path}: its last line is not `EXIT <code>`")
    facts = {"exit": int(m.group(1))}
    if facts["exit"] == 0:
        sys.exit(f"rowgen: attempt log {path}: EXIT 0: an import that passed is no compile status text here "
                 f"(params/boxc.sh compiles a row over it)")
    for k, pat in ATTEMPT_LOG.items():
        g = re.search(pat, text, re.M)
        if not g:
            sys.exit(f"rowgen: attempt log {path}: no {k} ({pat!r}): the stop of an import that failed is not read")
        facts[k] = g.group(1)
    facts["sound_named"] = "check_sound" in text
    return facts


def attempt_record(job, log, declared):
    """The record line of attempts.txt for job's step-4 log and its export's declared.txt (ATTEMPTS)."""
    f = parse_attempt_log(log)
    names = open(declared, encoding="utf-8").read().split("\n")
    names = names[:-1] if names and names[-1] == "" else names
    pos = {}
    for i, n in enumerate(names, 1):
        if n == f["const"] or n in ATTEMPT_CHECKS:
            pos.setdefault(n, i)
    certs = [i for i, n in enumerate(names, 1) if re.fullmatch(r"LeanCodegenEntryCertificate\..*\.certificate", n)]
    if f["const"] not in pos or not any(n.endswith(".check_sound") for n in pos) or not certs:
        sys.exit(f"rowgen: {declared}: lacks the stop {f['const']}, a soundness theorem of ATTEMPT_CHECKS or a certificate")
    sha = lambda q, n=64: hashlib.sha256(open(q, "rb").read()).hexdigest()[:n]
    fields = [("job", job), ("log", os.path.basename(log)), ("log_sha256", sha(log)), ("origin", os.path.relpath(os.path.abspath(log), os.path.join(HERE, "..", "..", "..", ".."))),
              ("boximport", f["boximport"]), ("declared_sha256", sha(declared, 16)), ("declared", str(len(names))),
              ("certificates", f"{certs[0]}-{certs[-1]}:{len(certs)}")] + [(f"pos:{n}", str(i)) for n, i in pos.items()]
    return "\t".join(f"{k}={v}" for k, v in fields)


def read_attempts(d):
    """Set d's attempt records [{key: value, "facts": parse_attempt_log}] (ATTEMPTS): exit at a record
    without a key, a copy whose sha256 is not its record's, a log that is not its record's export or stop,
    or a log of the directory with no record."""
    ad = attempts_dir(d)
    idx = os.path.join(ad, "attempts.txt")
    if not os.path.exists(idx):
        if os.path.isdir(ad) and any(f.endswith(".log") for f in os.listdir(ad)):
            sys.exit(f"rowgen: {ad}: attempt logs without {idx}")
        return []
    out = []
    for k, ln in enumerate(open(idx, encoding="utf-8"), 1):
        if ln.startswith("#") or not ln.strip():
            continue
        r = dict(x.split("=", 1) for x in ln.rstrip("\n").split("\t"))
        miss = [x for x in ATTEMPT_KEYS if x not in r]
        if miss:
            sys.exit(f"rowgen: {idx}:{k}: no {', '.join(miss)}")
        lp = os.path.join(ad, r["log"])
        got = hashlib.sha256(open(lp, "rb").read()).hexdigest() if os.path.exists(lp) else "MISSING"
        if got != r["log_sha256"]:
            sys.exit(f"rowgen: {idx}:{k}: {lp}: sha256 {got[:16]}, recorded {r['log_sha256'][:16]}")
        f = parse_attempt_log(lp)
        if f["boximport"] != r["boximport"] or "pos:" + f["const"] not in r:
            sys.exit(f"rowgen: {idx}:{k}: {lp} compiled BoxImport.v {f['boximport']} and stopped at {f['const']}; "
                     f"the record names {r['boximport']} and no position of it")
        r["facts"] = f
        out.append(r)
    logs = {r["log"] for r in out}
    extra = sorted(f for f in os.listdir(ad) if f.endswith(".log") and f not in logs)
    if extra:
        sys.exit(f"rowgen: {ad}: attempt logs with no record in attempts.txt: {' '.join(extra)}")
    return out


def attempt_text(d, r, export):
    """The sentence of the attempt record r of set d's export (ATTEMPTS)."""
    f = r["facts"]
    if f["step"] != export["step"]:
        sys.exit(f"rowgen: attempt {r['job']}: over ImportStep.vo {f['step']}, the export's step is {export['step']}")
    stop = int(r["pos:" + f["const"]])
    checks = [(n, int(r["pos:" + n])) for n in ATTEMPT_CHECKS if "pos:" + n in r]
    sound = [i for n, i in checks if n.endswith(".check_sound")]
    a, rest = r["certificates"].split("-"), None
    first, (last, k) = a[0], a[1].split(":")
    at = (f"it stopped at BoxImport.v:{f['file_line']}, at {f['const']} (delta-box.ndjson:{f['delta_line']}; "
          f"declaration {stop} of {r['declared']} of the export's log/declared.txt, sha256 {r['declared_sha256']}, where "
          + ", ".join(f"{n} is {i}" for n, i in checks) + f" and the {k} certificates are {first}-{last}), "
          f"\"{f['reason']}\" after {f['secs']} s, step 4 exit {f['step_exit']}, EXIT {f['exit']}: no "
          f"BoxImport.vo, {f['pa']} Print Assumptions outputs")
    if stop < min(sound) and not f["sound_named"]:
        verdict = "it failed before `check_sound`, which the import never reached:"
    else:
        verdict = "it failed after the import reached `check_sound`:"
    return (f"A run tried the Rocq compile of that import "
            f"(box-export.sh step 4, every line limit {f['line_timeout']} s; its log is copied to "
            f"audit/bridge/certify/params/rowgen/{d}/attempts/{r['log']}, sha256 {r['log_sha256'][:16]}), and "
            f"{verdict} {at}.")


def box_status(d, quarter, export):
    """Set d's compile status text after "BoxImport.vo does not exist: " (t4_box_subst) and the start of
    the template's next sentence: no export (export None), or the export and each of its attempts
    (ATTEMPTS), or that no Rocq compile of it was tried; exit at an attempt of another export."""
    if not export:
        return None
    atts = read_attempts(d)
    other = [r["job"] for r in atts if r["boximport"] != export["boximport"]]
    if other:
        sys.exit(f"rowgen: set {d}: attempts {' '.join(other)} compiled no export the set names "
                 f"(BoxImport.v {export['boximport']})")
    text = (f"a run {export['text']}.  "
            + ("  ".join(attempt_text(d, r, export) for r in atts) if atts
               else "No Rocq compile of that import has been tried.")
            + "  params/check-c4link.sh skips this file, and its report line for the row is")
    lead = "   does not count this row.  BoxImport.vo does not exist: "
    w = textwrap.fill(text, 110, initial_indent=" " * len(lead), subsequent_indent="   ",
                      break_on_hyphens=False, break_long_words=False)
    return w[len(lead):]


def repo_dir(repo):
    """The directory LeanCodegenEntryCertificate/ of a set's certificate files in the repository (the set's
    `repo`), relative to audit/bridge/certify."""
    return f"{repo['dir']}/LeanCodegenEntryCertificate"


def repo_text(repo, one):
    """The location and provenance of a set's certificate files in the repository:
    of one row's file (one) or of all of them, and that restoring them validates
    nothing against the current pipeline."""
    it, they, files = ("it", "it is", "the file") if one else ("them", "they are", "the files")
    return (f"{files.capitalize()} {'was' if one else 'were'} restored in commit {repo['commit']} by "
            f"measure/t4entry.py regen, which reran the recorded certify executable of run {repo['run']} "
            f"at the run's tree {repo['tree']} and installed {it} only because "
            f"{'its sha256 is' if one else 'each sha256 is'} the one measure/t4-entry.txt records; rowgen.py "
            f"checks that sha256 at every regen and regen-check (set_certs_check: no file missing, none extra). "
            f"Restoring {it} validates nothing against the current pipeline: {they} certify's output at "
            f"{repo['tree']}, not this tree's.")


def t4_box_subst(d, quarter, certs, repo=None, status=None):
    """The substitutions of the Box files' header texts (render_box) for the t4 set whose directory is d
  per form: the set's file, table, certificate record, probe and step.  Each
    must apply to a Box file of its form, or occur in the form's template when the set has no row of it.
    repo: the set's certificate files are in the repository (t4_set), and
    the text names their location and provenance; status: the set's compile status text after
    "BoxImport.vo does not exist: " up to the template's "and its report line for the row is" (box_status;
    default: no export exists)."""
    if repo:
        where = f"audit/bridge/certify/{repo_dir(repo)}/"
        frag_cert, calls_cert = f"whose entry\n   certificate {where}", f"whose entry certificate\n   {where}"
        prov = "\n" + "\n".join(textwrap.wrap(repo_text(repo, True), 100, initial_indent="   ", subsequent_indent="   ",
                                               break_on_hyphens=False, break_long_words=False))
        frag_new = (f".lean is in the fragment form\n   (its import, which is rowgen.py's set_form); params/check-c4link.sh "
                    f"compiles it in fail mode\n   when $C4_BOX/BoxImport.vo exists (params/check-t4.sh's overlay; the import "
                    f"of\n   {d}/release/BoxProbe.lean's closure, ONE for every {d} row, over the {quarter} bridge's step, not\n"
                    f"   the certify set's probe).{prov}")
        calls_new = (f"imports LeanCodegen.EndToEnd.EntryCheck.Calls, as rowgen.py's set_form records); params/check-c4link.sh\n"
                     f"   compiles it in fail mode when $C4_BOX/BoxImport.vo exists (params/check-t4.sh's overlay; the\n"
                     f"   import of {d}/release/BoxProbe.lean's closure, ONE for every {d} row of both forms, over the\n"
                     f"   {quarter} bridge's step).{prov}")
    else:
        frag_cert = f"whose entry\n   certificate (not in the repository: {certs}) LeanCodegenEntryCertificate/"
        calls_cert = f"whose entry certificate\n   (not in the repository: {certs}) LeanCodegenEntryCertificate/"
        frag_new = (f".lean is in the fragment form\n   (rowgen.py's set_form); params/check-c4link.sh compiles it in fail mode when $C4_BOX/BoxImport.vo\n"
                    f"   exists (params/check-t4.sh's overlay; the import of {d}/release/BoxProbe.lean's closure, ONE for\n"
                    f"   every {d} row, over the {quarter} bridge's step, not the certify set's probe).")
        calls_new = (f"is recorded so: rowgen.py's set_form); params/check-c4link.sh compiles it in fail mode when\n"
                     f"   $C4_BOX/BoxImport.vo exists (params/check-t4.sh's overlay; the import of {d}/release/BoxProbe.lean's\n"
                     f"   closure, ONE for every {d} row of both forms, over the {quarter} bridge's step).")
    common = [("(* audit/bridge/certify/params/release/ReleaseBox_", f"(* audit/bridge/certify/params/{d}/release/ReleaseBox_"),
              # the compile status: the set's probe and job
              # the set's export and attempts (box_status) with the
              # template's next words, so that the text is wrapped as one paragraph
              ("the Box import of release/BoxProbe.lean's\n   closure over the certify step has not passed.  "
               "params/check-c4link.sh skips this file,\n   and its report line for the row is",
               status or f"no export of {d}/release/BoxProbe.lean's\n   closure over the {quarter} step exists.  "
               "params/check-c4link.sh skips this file,\n   and its report line for the row is"),
              ("A run at tree 2d7e6639c (certify step a0422421f194) compiled it with",
               f"A run at tree 22cb510ec (the {quarter} step) compiled it with")]
    return {
        "fragment": common + [
            (" of\n   the certify table audit/bridge/certify/entries.txt (", f" of\n   the {d} table rowgen/{d}/entries.txt ("),
            ("whose entry\n   certificate audit/bridge/certify/entry/LeanCodegenEntryCertificate/", frag_cert),
            (".lean exists\n   (mkentry.py); params/check-c4link.sh compiles it in fail mode when $C4_BOX/BoxImport.vo exists\n"
             "   (params/box-export.sh: the import of release/BoxProbe.lean's closure, ONE for every row, over the\n"
             "   certify bridge's step).", frag_new),
        ],
        "calls": common + [
            (" of the certify table\n   audit/bridge/certify/entries.txt (", f" of the {d} table\n   rowgen/{d}/entries.txt ("),
            ("whose entry certificate\n   audit/bridge/certify/entry/LeanCodegenEntryCertificate/", calls_cert),
            ("imports LeanCodegen.EndToEnd.EntryCheck.Calls; mkentry.py); params/check-c4link.sh compiles it in\n"
             "   fail mode when $C4_BOX/BoxImport.vo exists (params/box-export.sh: the import of\n"
             "   release/BoxProbe.lean's closure, ONE for every row of both forms, over the certify bridge's step).",
             calls_new),
        ],
    }


def t4_set(d, quarter, certs, repo=None, export=None):
    """The t4 row set of directory d and quarter q: certs, the record of its certificate files; repo,
    when the files are in the repository: dir (under audit/bridge/certify, holding
    LeanCodegenEntryCertificate/), run (measure/t4-entry.txt's run, by t4entry.py), job (the run's job),
    tree (the run's tree), commit and restore (the commit and job that restored them); export,
    the set's export of its probe: job, text, boximport (its BoxImport.v sha256) and
    step (its ImportStep.vo md5), whose attempts (ATTEMPTS) give the Box files' compile status
    (box_status, t4_box_subst)."""
    return {"entries": os.path.join(TDIR, d, "entries.txt"), "table": os.path.join(TDIR, d, "rows.txt"),
            "dir": d, "subst": t4_subst(d), "box": True, "quarter": quarter, "source": T4_SOURCE,
            "certs": certs, "repo": repo, "export": export,
            "box_subst": t4_box_subst(d, quarter, certs, repo, box_status(d, quarter, export))}


SETS = {
    "certify": {"entries": os.path.normpath(os.path.join(HERE, "..", "entries.txt")),
                "table": os.path.join(TDIR, "rows.txt"), "dir": "", "subst": [], "box": True, "quarter": None, "source": None},
    "t4": t4_set("t4", "t4q2", "run t4q2-entry's files, measure/t4.txt's t4q2 line"),
    "t4q1": t4_set("t4q1", "t4q1", "run t4q1-entry's files, sha256 in measure/t4-entry.txt",
                   repo={"dir": "t4/t4q1", "run": "t4q1-entry", "job": "t4q1-entry", "tree": "99e7f464c",
                         "commit": "3c807a421", "restore": "t4q1"},
                   # The export of the probe (job below), box-export.sh steps
                   # 1-3; its attempts: rowgen/t4q1/attempts/
                   export={"job": "t4q1x", "boximport": "70b947784cc4c869", "step": "92b0113c2acb",
                           "text": "exported t4q1/release/BoxProbe.lean's closure (the probe of tree 4e31b1596, the "
                                   "quarter's library at 99e7f464c) over the t4q1 step (ImportStep.vo md5 92b0113c2acb; "
                                   "box-export.sh steps 1-3: BoxImport.v sha256 70b947784cc4c869, 12028 constants over "
                                   "the step, no axiom in the delta, not in the repository)"}),
}
SET = os.environ.get("ROWGEN_SET") or "certify"
if SET not in SETS:
    sys.exit(f"rowgen: ROWGEN_SET={SET}: no such row set ({', '.join(SETS)})")
TABLE = os.environ.get("ROWGEN_TABLE") or SETS[SET]["table"]
TEMPLATE_ROW = "Certify2_classify"
FLAGS = ["optim_for_size", "propagate_float_constants", "generate_float_constants", "va_strict",
         "optim_tailcalls", "optim_constprop", "optim_CSE", "optim_redundancy", "debug"]
FIELDS = ["win64", "debug", "flags", "symbols", "switch", "ifconv", "enum", "regalloc"]
WORDS = "no one two three four five six seven eight nine".split()


def templates():
    return sorted(f[:-5] for f in os.listdir(TDIR) if f.endswith(".v.in"))


def table():
    rows = {}
    for ln in open(TABLE):
        ln = ln.split("#", 1)[0].split()
        if not ln:
            continue
        if len(ln) != 1 + len(FIELDS):
            sys.exit(f"rowgen: {TABLE}: {' '.join(ln)}: {1 + len(FIELDS)} fields expected")
        rows[ln[0]] = dict(zip(FIELDS, ln[1:]))
    return rows


def from_rec(path):
    """The table fields of one record (run-row.sh's rec.txt)."""
    val, flags, syms, n = {}, [], [], {"switch": 0, "ifconv": 0, "enum": 0, "regalloc": 0}
    for ln in open(path):
        w = ln.split()
        if not w:
            continue
        if w[0] == "Archi.win64":
            val["win64"] = w[1]
        elif w[0].startswith("Compopts."):
            f = w[0][len("Compopts."):]
            if f not in FLAGS:
                sys.exit(f"rowgen: {path}: unknown switch {f}")
            flags.append(f)
            if f == "debug":
                val["debug"] = w[1]
        elif w[0] == "SelectOp.symbol_is_relocatable":
            syms.append(int(w[1]))
        elif w[0] == "Selection.compile_switch":
            n["switch"] += 1
        elif w[0] == "Selection.if_conversion_heuristic":
            n["ifconv"] += 1
        elif w[0] == "Linearize.enumerate_aux":
            n["enum"] += 1
        elif w[0] == "Allocation.regalloc":
            n["regalloc"] += 1
    if "win64" not in val:
        sys.exit(f"rowgen: {path}: no Archi.win64 line")
    return {"win64": val["win64"], "debug": val.get("debug", "unread"),
            "flags": ",".join(f for f in FLAGS if f in flags) or "-",
            "symbols": ",".join(str(s) for s in sorted(set(syms))) or "-",
            **{k: str(v) for k, v in n.items()}}


def line(m, r):
    return " ".join([m] + [r[k] for k in FIELDS])


def word(k):
    return WORDS[k] if k < len(WORDS) else str(k)


def qdoc(r):
    read = [f for f in r["flags"].split(",") if f != "-"]
    unread = [f for f in FLAGS if f not in read]
    if not unread:
        par = "every switch is read at this row"
    elif unread == FLAGS[:3]:
        par = "optim_for_size and the two float switches are not read at this row"
    else:
        par = ", ".join(unread) + (" is" if len(unread) == 1 else " are") + " not read at this row"
    nsym = 0 if r["symbols"] == "-" else len(r["symbols"].split(","))
    sw = int(r["switch"])
    text = (f"(** The row's queries: the {word(len(read))} switches the record shows read ({par}), "
            f"win64, the {nsym} idents of symbol_is_relocatable, should_inline at each internal "
            f"function of [inlining_input_row], the {sw} recorded compile_switch call{'' if sw == 1 else 's'}, "
            f"no if_conversion_heuristic call, more_likely at each [Sifthenelse] of the CminorSel "
            f"program, and the {r['enum']} + {r['regalloc']} recorded calls of enumerate_aux and regalloc. *)")
    return textwrap.fill(text, width=94, subsequent_indent="    ", break_long_words=False,
                         break_on_hyphens=False)


def render(m, r):
    bad = [f"{k} = {r[k]}" for k, want in (("win64", "false"), ("debug", "false"), ("ifconv", "0")) if r[k] != want]
    if "debug" not in r["flags"].split(","):
        bad.append("debug not read")
    if bad:
        sys.exit(f"rowgen: row {m}: the templates are written for win64 = false, debug = false and read, "
                 f"no if_conversion_heuristic call; this row has {', '.join(bad)}")
    if not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", m):
        sys.exit(f"rowgen: {m}: not a module name")
    gen = "" if m == TEMPLATE_ROW else (
        f"(* Generated by audit/bridge/certify/params/rowgen.py at the row {m} (rowgen/rows.txt) from\n"
        f"   its template, written from the file of the row {TEMPLATE_ROW}; the next\n"
        f"   comment is the template's. *)\n")
    flags = "; ".join("F_" + f for f in r["flags"].split(",") if f != "-")
    syms = "; ".join(f"{s}%positive" for s in r["symbols"].split(",") if s != "-")
    out = {}
    for t in templates():
        s = open(os.path.join(TDIR, t + ".v.in")).read()
        s = (s.replace("@GEN@", gen).replace("@QDOC@", qdoc(r)).replace("@QFLAGS@", flags)
              .replace("@QSYMBOL@", syms).replace("@M@", m))
        left = re.findall(r"@[A-Z]+@", s)
        if left:
            sys.exit(f"rowgen: {t}.v.in: unknown placeholders {sorted(set(left))}")
        out[f"{t}_{m}.v"] = set_text(s)
    return out


def render_at(m, r, tag, functor, logical):
    """The RowC files of row m at the instance FUNCTOR(Row).M (see the usage)."""
    for x, what in ((tag, "TAG"), (logical, "LOGICAL")):
        if not re.fullmatch(r"[A-Z][A-Za-z0-9]*", x):
            sys.exit(f"rowgen: {what} {x}: not a capitalized identifier")
    if not re.fullmatch(r"[A-Z][A-Za-z0-9_]*(\.[A-Za-z][A-Za-z0-9_]*)+", functor):
        sys.exit(f"rowgen: FUNCTOR {functor}: not a dotted path")
    lib, inst, rc = functor.rsplit(".", 1)[0], f"Row{tag}", re.compile(r"\bRowC\.")
    gen = (f"(* Generated by audit/bridge/certify/params/rowgen.py at {m} {tag} {functor} {logical}: the file\n"
           f"   RowC<S>_{m}.v of rowgen.py gen with Make(Row)'s instance {inst} := {functor}(Row).M\n"
           f"   (Row{tag}At_{m}.v) in place of Endpoint_{m}.RowC; the comment below is the template's. *)\n")
    out = {f"Row{tag}At_{m}.v": (
        SPDX + f"(* Generated by audit/bridge/certify/params/rowgen.py at {m} {tag} {functor} {logical}. *)\n"
        f"(** Make(Row) at the row {m}'s recorded Parameters (Endpoint_{m}.Row) as {functor} builds it:\n"
        f"    [{tag}I := {functor} Row] and its compiler [{inst} := {tag}I.M], the instance at which\n"
        f"    {tag}I's theorems take Make(Row)'s compilation equation (the inductive types and opaque\n"
        f"    constants of a functor application are its own, so the equation is proved here, at this\n"
        f"    instance, not carried over from Endpoint_{m}.RowC). *)\n"
        f"From LeanCodegenParams Require Import Endpoint_{m}.\n"
        f"Require {lib}.\n\n"
        f"Module {tag}I := {functor} Row.\n"
        f"Module {inst} := {tag}I.M.\n")}
    for name, s in render(m, r).items():
        if not name.startswith("RowC"):
            continue
        new = f"Row{tag}" + name[len("RowC"):]
        s = s.replace(f"Endpoint_{m}.RowC", f"Row{tag}At_{m}.{inst}")
        s = rc.sub(inst + ".", s)
        lines, req = [], []
        for ln in s.split("\n"):
            g = re.fullmatch(r"From LeanCodegenParams Require Import (.*)\.", ln)
            if g:
                mods = g.group(1).split()
                keep = [x for x in mods if not x.startswith("RowC")]
                req += [f"Row{tag}" + x[len("RowC"):] for x in mods if x.startswith("RowC")]
                if f"Endpoint_{m}" in keep:
                    req.insert(0, f"Row{tag}At_{m}")
                if keep:
                    lines.append("From LeanCodegenParams Require Import " + " ".join(keep) + ".")
                continue
            if req and not ln.startswith("From "):
                lines.append(f"From {logical} Require Import " + " ".join(req) + ".")
                req = []
            lines.append(ln)
        s = "\n".join(lines)
        if new.startswith(f"Row{tag}Clight_"):
            cut = s.index("(** The row's stock endpoint at [asm13]")
            s = s[:cut] + "Print Assumptions clight_asm_eq.\n"
        if re.search(r"\bRowC\b", re.sub(r"\(\*.*?\*\)", "", s, flags=re.S)):
            sys.exit(f"rowgen: {new}: RowC left outside comments")
        out[new] = SPDX + gen + s[len(SPDX):]   # s starts with its template's SPDX line
    return out


RELEASE_TEMPLATE = os.path.join(TDIR, "release", "ReleaseRow.v.in")
SPDX = "(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)\n"   # the first line of every .v file written here, as of the templates
RELEASE_DIR = os.path.join(HERE, SETS[SET]["dir"], "release")
ENTRIES = os.environ.get("ROWGEN_ENTRIES") or SETS[SET]["entries"]
SETS[SET] = dict(SETS[SET], table=TABLE, entries=ENTRIES)  # ROWGEN_TABLE, ROWGEN_ENTRIES: the current set's
HITS = {}


def use_set(name):
    """Make the row set name the current one (its tables and release directory); returns the previous."""
    global SET, TABLE, ENTRIES, RELEASE_DIR
    prev = (SET, TABLE, ENTRIES, RELEASE_DIR)
    SET, TABLE, ENTRIES = name, SETS[name]["table"], SETS[name]["entries"]
    RELEASE_DIR = os.path.join(HERE, SETS[name]["dir"], "release")
    return prev


def restore_set(prev):
    global SET, TABLE, ENTRIES, RELEASE_DIR
    SET, TABLE, ENTRIES, RELEASE_DIR = prev


def table_word():
    """The current set's row table in messages."""
    return "certify's table" if SET == "certify" else f"row set {SET}'s table"


def set_text(s):
    """The current set's text of a generated file: the certify set's with the set's substitutions."""
    for old, new in SETS[SET]["subst"]:
        if old in s:
            HITS[(SET, old)] = HITS.get((SET, old), 0) + 1
            s = s.replace(old, new)
    return s


def read_source(src):
    """measure/t4.txt (src) and measure/t4-entry.txt (T4_ENTRY, when it exists): ({(quarter, tag): row
    line's fields}, why) with why(f, full) None when the row line f is composed (yes), c4 ok, c5 covered,
    frontend ok, release application checked, with an entry certificate (from t4-entry.txt: a line of
    its quarter whose function is full, any function of its short name when full is None), else the
    reason."""
    nocert, seen, entcert = {}, {}, {}
    for ln in open(src, encoding="utf-8"):
        g = re.match(r"# (t4q[0-9]+): .*entry certificates \(job [^)]*\): ([0-9]+) of ([0-9]+)(?:, (.*?) not in the fragment)?", ln)
        if g:
            nocert[g.group(1)] = set(re.split(r",? and |, ", g.group(4))) if g.group(4) else set()
            if len(nocert[g.group(1)]) != int(g.group(3)) - int(g.group(2)):
                sys.exit(f"rowgen: {src}: {g.group(1)}'s entry certificates: {g.group(2)} of {g.group(3)} but "
                         f"{len(nocert[g.group(1)])} rows not in the fragment")
            continue
        f = ln.rstrip("\n").split("\t")
        if not ln.startswith("#") and len(f) == 14 and re.fullmatch(r"t4q[0-9]+", f[0]):
            seen[(f[0], f[13])] = f  # a quarter's rerun line replaces its earlier line
    if os.path.exists(T4_ENTRY):
        for ln in open(T4_ENTRY, encoding="utf-8"):
            e = ln.rstrip("\n").split("\t")
            if ln.startswith("#") or not ln.strip():
                continue
            if len(e) != 8 or not re.fullmatch(r"t4q[0-9]+", e[0]):
                sys.exit(f"rowgen: {T4_ENTRY}: not a line of 8 fields (quarter, function, ...): {ln[:80]!r}")
            if e[3].startswith("0/0/") and e[6].startswith("0/0/"):  # both consumers: exit 0, 0 errors
                entcert.setdefault((e[0], e[1].rsplit(".", 1)[-1]), set()).add(e[1])

    def why(f, full=None):
        if (f[5], f[6], f[7], f[8], f[9]) != ("yes", "ok", "covered", "ok", "checked"):
            return f"composed {f[5]}, c4 {f[6]}, c5 {f[7]}, frontend {f[8]}, release application {f[9]}"
        if full in entcert.get((f[0], f[2]), ()) or full is None and (f[0], f[2]) in entcert:
            return None
        if f[0] not in nocert:
            return (f"its quarter {f[0]} has no entry-certificate line and {os.path.basename(T4_ENTRY)} no line "
                    f"of it with both consumers at exit 0")
        if f[2] in nocert[f[0]]:
            return f"no entry certificate ({f[2]} is not in the fragment)"
        return None
    return seen, why


def source_rows(crows):
    """Set SET's rows checked against its source (measure/t4.txt, see the usage): each row is a row of
    the source in the set's quarter at its tag and function, composed (yes), c4 ok, c5 covered,
    frontend ok, release application checked, with an entry certificate (read_source); exit otherwise.
    Returns the source's rows of the set's quarter that qualify and are no row of the set (regen-check
    prints them, no error: a row needs its recorded line of rowgen/<set>/rows.txt first)."""
    src = SETS[SET]["source"]
    if src is None:
        return []
    seen, why = read_source(src)
    q = SETS[SET]["quarter"]
    for m, c in crows.items():
        f = seen.get((q, c["tag"]))
        other = sorted(k[0] for k in seen if k[1] == c["tag"])
        w = (f"its quarter is {' and '.join(other)}, not the set's {q}" if f is None and other else
             f"no row of it has the tag {c['tag']}" if f is None else
             f"its function is {f[2]}" if c["function"].rsplit(".", 1)[-1] != f[2] else why(f, c["function"]))
        if w:
            sys.exit(f"rowgen: row set {SET}: row {m} of {ENTRIES} is not a composed row of {src} with an "
                     f"entry certificate: {w}")
    tags = {c["tag"] for c in crows.values()}
    return [t for (fq, t), f in seen.items() if fq == q and why(f) is None and t not in tags]


def unset_quarters():
    """The rows of measure/t4.txt that qualify (read_source) in a quarter that no set has, {quarter: [tag]}."""
    seen, why = read_source(T4_SOURCE)
    have = {v["quarter"] for v in SETS.values() if v["quarter"]}
    out = {}
    for (fq, t), f in seen.items():
        if fq not in have and why(f) is None:
            out.setdefault(fq, []).append(t)
    return out


def certify_rows():
    """The rows of the certify table (release.py's read_table), by their entry name S."""
    sys.path.insert(0, os.path.dirname(HERE))
    import release  # noqa: E402  (audit/bridge/certify/release.py: read_table, row_ids, rocq_int)
    out = {}
    for row in release.read_table(ENTRIES):
        if "refused" in row:
            continue
        s, x, rowid, tag = release.row_ids(row)
        if s in out:
            sys.exit(f"rowgen: {ENTRIES}: two rows of the entry {s}")
        out[s] = dict(row, s=s, x=x, rowid=rowid, tag=tag, value_text=release.rocq_int(row["value"]))
    source_rows(out)
    return out


def release_rows(rows, crows):
    """The rows of certify's table (entries.txt, in its order) and those of them without a recorded
    line of rowgen/rows.txt (the row list is certify's table, never a hand list)."""
    ms = list(crows)
    return ms, [m for m in ms if m not in rows]


def missing_msg(m):
    return (f"rowgen: row {m} of {ENTRIES}: no line in {TABLE} (its recorded Parameters; "
            f"rowgen.py line {m} REC prints it from run-row.sh's record)")


def render_release(m, crows):
    """ReleaseRow_m.v: the release application of the certify row m at Make(Row) (see the usage)."""
    c = crows.get(m)
    if c is None:
        sys.exit(f"rowgen: {m}: no row of {ENTRIES} has the Lean Entry constant BridgeCertifyEntry.{m}")
    if c["const"] != f"BridgeCertifyEntry.{m}" or c["x"] != f"{m}Wrap":
        sys.exit(f"rowgen: {m}: the row of {ENTRIES} names {c['const']} and {c['x']}, not BridgeCertifyEntry.{m}")
    s = open(RELEASE_TEMPLATE).read()
    for k, v in (("@MODULE@", c["module"]), ("@FUNCTION@", c["function"]), ("@WORD@", c["word"]),
                 ("@CONST@", c["const"]), ("@ENTRY@", c["const"].replace(".", "_")), ("@ROWID@", c["rowid"]),
                 ("@TAG@", c["tag"]), ("@X@", c["x"]), ("@VALUE@", c["value_text"]), ("@M@", m)):
        s = s.replace(k, v)
    left = re.findall(r"@[A-Z]+@", s)
    if left:
        sys.exit(f"rowgen: {RELEASE_TEMPLATE}: unknown placeholders {sorted(set(left))}")
    return set_text(s)


# The release
# theorem of a row with no Box premise, at the imported general check.  ONE export for every row:
# release/BoxProbe.lean (render_box_probe), the Lean module BridgeReleaseBox whose theorem [box : True]
# closes over BridgeGeneralEntry.Entry.check_sound (audit/bridge/compose/GeneralEntryStatement.lean,
# every entry and certificate; its type names Entry.check) and over the entry certificate of every
# row that has one (mkentry.py's file, its Lean namespace LeanCodegenEntryCertificate.<function>);
# params/box-export.sh exports it over the certify bridge's step as the Rocq module BOX_IMPORT (Error
# Mode Fail; rocq-lean-import names a constant with '.' as '_').  Each row's ReleaseBox_<M>.v
# (render_box) is the row's <tag>_release_checked at the imported Entry.check, the imported
# Entry.check_sound, the row's imported certificate and h, the imported check at the row reduced to true
# by BOX_REDUCTION: no Rocq definition between the imported theorem and release_checked's binder.
BOX_TEMPLATE = os.path.join(TDIR, "release", "ReleaseBox.v.in")
# The
# template of each form (cert_form).  A calls-form row is an instance of the SAME theorem
# (ReleaseAt's release_checked in ReleaseMake.v, through ReleaseRow_<M>'s release_checked) at
# Certificate := the imported EntryCheck.Calls.Certificate, check := fun e c => the imported
# EntryCheck.Calls.check at e's fields and c, check_sound := fun e c h => the imported
# EntryCheck.Calls.check_sound at e's fields and h (temp := e.temp): two terms of the application, no
# Rocq definition and no new Lean statement between.
BOX_TEMPLATES = {"fragment": BOX_TEMPLATE, "calls": os.path.join(TDIR, "release", "ReleaseBoxCalls.v.in")}
BOX_PROBE = "BoxProbe.lean"
BOX_IMPORT = "CertBox.BoxImport"
CERT_DIR = os.path.normpath(os.path.join(HERE, "..", "entry", "LeanCodegenEntryCertificate"))
# The proof of h at a row (Rocq's vm_compute or the kernel's
# conversion; release_checked fixes no strategy): the kernel's conversion, exact_no_check of the
# imported eq_refl at Bool_true, so that the kernel decides check e c = Bool_true at Qed with no
# evaluation tactic (a measured table has
# vm_compute blocked at every UInt32/Char/String value of the import, unary Nat, and the kernel
# deciding the small ones in 0.008-0.017 s).  One constant for every row; changing it is one line here
# and `rowgen.py regen`.
BOX_REDUCTION = "exact_no_check (LeanImport.Lean.eq_refl Bridge.ImportStep.Bool_true)."
# The Rocq projections of BridgeGeneralEntry.Entry (audit/bridge/compose/GeneralEntryStatement.lean)
# that the calls template applies to an entry, each from the module that declares it: the
# certify bridge's step declares the fields of Entry.Runs (input, callee, entry, temp, fn,
# arguments and word, the closure of the step's theorems); `result` is used by Entry.check alone,
# so the delta of BoxProbe.lean's closure over the step declares it in BOX_IMPORT.  box-export.sh checks
# every name a ReleaseBox file takes from Bridge.ImportStep against the step and every name it takes
# from BOX_IMPORT against the delta, at the export.
ENTRY_FIELDS = {"input": "Bridge.ImportStep", "callee": "Bridge.ImportStep", "entry": "Bridge.ImportStep",
                "temp": "Bridge.ImportStep", "fn": "Bridge.ImportStep", "arguments": "Bridge.ImportStep",
                "result": BOX_IMPORT, "word": "Bridge.ImportStep"}


def tag_of(name, names=()):
    """mkentry.py's tag_of: '.' as _2e_ and, where another name of the table `names` gives a tag that
    differs only in case, an uppercase letter at a position where the two differ as its hex code (A as
    _41_), so that no two certificate files of a table differ only in case."""
    tag = name.replace(".", "_2e_")
    twins = [t for t in (n.replace(".", "_2e_") for n in names) if t != tag and t.lower() == tag.lower()]
    return "".join(f"_{ord(ch):02x}_" if ch.isupper() and any(t[i] != ch for t in twins) else ch
                   for i, ch in enumerate(tag))


def table_functions():
    """The functions of the current set's table ENTRIES (release.py's read_table, refused rows left out)."""
    if os.path.dirname(HERE) not in sys.path:
        sys.path.insert(0, os.path.dirname(HERE))
    import release  # noqa: E402  (audit/bridge/certify/release.py)
    return [row["function"] for row in release.read_table(ENTRIES) if "refused" not in row]


def cert_file(c):
    """The entry certificate file's name (no .lean) of the row c of the current set's table:
    mkentry.py's tag_of over the functions of that table."""
    return tag_of(c["function"], table_functions())


# The two forms of an entry certificate file (mkentry.py): the fragment form imports
# LeanCodegen.EndToEnd.EntryCheck (EntryCheck.Certificate, checked by Entry.check: ReleaseBox.v.in);
# the calls form (Certify4_addOne) imports LeanCodegen.EndToEnd.EntryCheck.Calls
# (EntryCheck.Calls.Certificate, checked by EntryCheck.Calls.check: ReleaseBoxCalls.v.in).
# Both are box rows and BoxProbe.lean closes over both soundness theorems (there is no separate calls-form Entry
# bridge: release_checked takes Certificate, check and check_sound as arguments).
CERT_FORMS = {"LeanCodegen.EndToEnd.EntryCheck": "fragment", "LeanCodegen.EndToEnd.EntryCheck.Calls": "calls"}


# The entry forms of measure/t4-entry.txt's fifth column in the fragment form (mkentry.py's routes of
# EntryCheck.check); `calls F` is the calls form (fuel F).
FRAGMENT_ROUTES = ("return", "straightLine", "casesLine")


def set_form(c):
    """The form of the entry certificate of the row c of a t4 set (when the set's
    files are in the repository, cert_form checks each file's import against it): the entry form of the
    last line of measure/t4-entry.txt at the set's quarter and c's function with both consumers at exit
    0 (`calls F`: "calls", a FRAGMENT_ROUTES route: "fragment"; exit at another), else "fragment"
    (read_source gives c an entry certificate only by such a line or by its quarter's line of
    measure/t4.txt, whose certificates are of the fragment form)."""
    form = None
    if os.path.exists(T4_ENTRY):
        for ln in open(T4_ENTRY, encoding="utf-8"):
            e = ln.rstrip("\n").split("\t")
            if (not ln.startswith("#") and len(e) == 8 and e[0] == SETS[SET]["quarter"] and e[1] == c["function"]
                    and e[3].startswith("0/0/") and e[6].startswith("0/0/")):
                form = e[4]
    if form is None or form in FRAGMENT_ROUTES:
        return "fragment"
    if form.split()[0] == "calls":
        return "calls"
    sys.exit(f"rowgen: {T4_ENTRY}: {c['function']}: entry form {form!r}, neither calls nor one of {FRAGMENT_ROUTES}")


def set_cert_dir():
    """The directory LeanCodegenEntryCertificate/ of the current set's certificate files: ../entry's at
    the certify set, the set's `repo` one (or ROWGEN_SET_CERTS's) at a set whose files are in the
    repository, else None."""
    if SETS[SET]["source"] is None:
        return CERT_DIR
    if SETS[SET].get("repo"):
        if os.environ.get("ROWGEN_SET_CERTS"):
            return os.path.join(os.environ["ROWGEN_SET_CERTS"], "LeanCodegenEntryCertificate")
        return os.path.normpath(os.path.join(HERE, "..", repo_dir(SETS[SET]["repo"])))
    return None


def t4entry():
    """measure/t4entry.py as a module (its table reader rows_of and sha256), at the table T4_ENTRY."""
    import importlib.util
    spec = importlib.util.spec_from_file_location("t4entry", os.path.join(HERE, "..", "measure", "t4entry.py"))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    mod.TABLE = T4_ENTRY
    return mod


CERTS_CHECKED = set()


def set_certs_check(crows):
    """At a set whose certificate files are in the repository: exit unless
    set_cert_dir() holds the file <F>.lean of every row of the set's table crows (a t4 set's every row has
    an entry certificate) and no file that is not the entry certificate of a line of the set's run at its
    quarter (t4entry.py's rows_of: the run's lines of measure/t4-entry.txt, one per function), each file
    with its line's entry certificate sha256.  A line of the run that no row of the set has is no error
    (regen-check notes a qualifying row the set lacks)."""
    d, repo = set_cert_dir(), SETS[SET]["repo"]
    if (SET, d) in CERTS_CHECKED:
        return
    te = t4entry()
    run = {te.tag_of(r["function"]) + ".lean": r for r in te.rows_of(repo["run"])
           if r["quarter"] == SETS[SET]["quarter"] and r["form"] != "none"}
    have = set(os.listdir(d)) if os.path.isdir(d) else set()
    bad = []
    for m, c in crows.items():
        f = cert_file(c) + ".lean"
        if f not in run:
            bad.append(f"{f}: no entry certificate of row {m} ({c['function']}) in run {repo['run']} at quarter "
                       f"{SETS[SET]['quarter']} ({T4_ENTRY})")
        elif f not in have:
            bad.append(f"{f}: MISSING")
    for f in sorted(have):
        if f not in run:
            bad.append(f"{f}: EXTRA (no line of run {repo['run']} at quarter {SETS[SET]['quarter']})")
        elif te.sha256(os.path.join(d, f)) != run[f]["entry"]:
            bad.append(f"{f}: DIFFERS {te.sha256(os.path.join(d, f))} (recorded {run[f]['entry']}, run {repo['run']})")
    if bad:
        sys.exit(f"rowgen: set {SET}: the certificate files of {d}: " + "; ".join(bad))
    CERTS_CHECKED.add((SET, d))


def cert_form(c):
    """The form of the certify row c's entry certificate file: None when there is no file, else
    "fragment" or "calls" by the file's EntryCheck import (exit at a file with neither or both); at a
    t4 set whose files are not in the repository, the records' (set_form); at one whose files are
  the file's, which must be set_form's."""
    d = set_cert_dir()
    if d is None:
        return set_form(c)
    p = os.path.join(d, cert_file(c) + ".lean")
    if not os.path.exists(p):
        return None
    forms = {CERT_FORMS[i] for i in re.findall(r"^import (\S+)$", open(p, encoding="utf-8").read(), re.M)
             if i in CERT_FORMS}
    if len(forms) != 1:
        sys.exit(f"rowgen: {p}: imports {sorted(forms) or 'neither'} of {sorted(CERT_FORMS)}, not one form")
    form = forms.pop()
    if SETS[SET]["source"] is not None and form != set_form(c):
        sys.exit(f"rowgen: {p}: the {form} form, but {T4_ENTRY} records the {set_form(c)} form (set_form)")
    return form


def box_rows(crows):
    """The rows of certify's table (in its order) that have an entry certificate file, of either form
    (none in a set without Box files, see the usage)."""
    if not SETS[SET]["box"]:
        return []
    if SETS[SET]["source"] is not None and SETS[SET].get("repo"):
        set_certs_check(crows)
    return [m for m, c in crows.items() if cert_form(c) is not None]


def cert_names(c):
    """(Lean name, Rocq name) of the [certificate] of the certify row c's entry certificate file: its
    namespace LeanCodegenEntryCertificate.<function> (each component quoted, mkentry.py), read from the
    file; exit when the file declares another namespace.  At a t4 set the names are mkentry.py's of c's
    function, which certify --emit-certificate's files declare too (LeanCodegenCertify.Certificate's
    entryText: `noncomputable def _root_.<namespace>.«certificate» :`); at a set
    whose files are in the repository, read from the file, which must declare that one certificate."""
    parts = ["LeanCodegenEntryCertificate"] + c["function"].split(".")
    want = ".".join(f"\u00ab{x}\u00bb" for x in parts)
    if set_cert_dir() is None:
        return want + ".certificate", "_".join(parts) + "_certificate"
    p = os.path.join(set_cert_dir(), cert_file(c) + ".lean")
    text = open(p, encoding="utf-8").read()
    if SETS[SET]["source"] is None:
        got, what = re.findall(r"^namespace (\S+)$", text, re.M), "namespace"
    else:
        got = re.findall(r"^noncomputable def _root_\.(\S+)\.\u00abcertificate\u00bb :$", text, re.M)
        what = "certificate declaration of the namespace"
    if got != [want]:
        sys.exit(f"rowgen: {p}: {what} {got}, not [{want!r}] (mkentry.py's of {c['function']})")
    return want + ".certificate", "_".join(parts) + "_certificate"


def render_box(m, crows):
    """ReleaseBox_m.v: the row's release theorem with no Box premise, at the imported check of the
    form of its entry certificate (BOX_TEMPLATES)."""
    render_release(m, crows)  # the same row checks
    c = crows[m]
    lean, rocq = cert_names(c)
    tpl = BOX_TEMPLATES[cert_form(c)]
    s = open(tpl).read()
    for k, v in (("@MODULE@", c["module"]), ("@FUNCTION@", c["function"]), ("@WORD@", c["word"]),
                 ("@CONST@", c["const"]), ("@ROWID@", c["rowid"]), ("@TAG@", c["tag"]),
                 ("@VALUE@", c["value_text"]), ("@M@", m), ("@CERTFILE@", cert_file(c)),
                 ("@CERTLEAN@", lean), ("@CERT@", rocq), ("@BOXIMPORT@", BOX_IMPORT),
                 ("@REDUCTION@", BOX_REDUCTION)):
        s = s.replace(k, v)
    for f, mod in ENTRY_FIELDS.items():
        s = s.replace(f"@F_{f}@", f"{mod}.BridgeGeneralEntry_Entry_{f}")
    left = re.findall(r"@[A-Za-z_]+@", s)
    if left:
        sys.exit(f"rowgen: {tpl}: unknown placeholders {sorted(set(left))}")
    s = set_text(s)
    form = cert_form(c)
    HITS[(SET, "box", form)] = HITS.get((SET, "box", form), 0) + 1
    for old, new in SETS[SET].get("box_subst", {}).get(form, []):
        if old in s:
            HITS[(SET, "box", form, old)] = HITS.get((SET, "box", form, old), 0) + 1
            s = s.replace(old, new)
    return s


def render_box_probe(crows):
    """release/BoxProbe.lean: the Lean side of the ONE export of the box rows of both forms (see above)."""
    ms = box_rows(crows)
    if not ms:
        sys.exit("rowgen: no row of certify's table has an entry certificate (no BoxProbe.lean)")
    none = [m for m in crows if m not in ms]
    frag = [m for m in ms if cert_form(crows[m]) == "fragment"]
    calls = [m for m in ms if cert_form(crows[m]) == "calls"]
    rows = "; ".join(f"{m} (`{crows[m]['function']}`{', calls form' if m in calls else ''})" for m in ms)
    if SETS[SET]["source"] is not None:
        return render_set_probe(crows, ms, none, frag, calls, rows)
    doc = (f"Generated by audit/bridge/certify/params/rowgen.py regen from certify's table audit/bridge/certify/entries.txt and the entry certificates of "
           f"audit/bridge/certify/entry/LeanCodegenEntryCertificate (mkentry.py); `rowgen.py regen-check` "
           f"compares it byte for byte. `box` is a theorem of type `True` whose proof closure is "
           f"`BridgeGeneralEntry.Entry.check_sound` (audit/bridge/compose/GeneralEntryStatement.lean: every "
           f"entry and certificate of the fragment form; its type names `Entry.check`), "
           f"`LeanCodegen.EndToEnd.EntryCheck.Calls.check_sound` (LeanCodegen/EndToEnd/EntryCheck/Calls.lean: "
           f"every entry and certificate of the calls form; its type names `Calls.check`) and the "
           f"certificate of each row below, in the table's order, each in the list of its form. "
           f"params/box-export.sh compiles it as the module `BridgeReleaseBox` (with "
           f"`BridgeGeneralEntry` the certify bridge step's module, compose/run.sh's copy of "
           f"GeneralEntryStatement.lean) and exports it over that step as the Rocq module {BOX_IMPORT}, "
           f"which each params/release/ReleaseBox_<M>.v requires. No definition or theorem but `box`. "
           f"Rows ({len(ms)} of the {len(crows)} of the table): {rows}. "
           + (f"Without an entry certificate: {', '.join(none)}." if none else "Every row has one."))
    wrapped = "\n".join(textwrap.wrap(doc, 100, break_on_hyphens=False, break_long_words=False))
    return ("/-\nCopyright (c) 2026 Robert Joseph George. All rights reserved.\n"
            "Released under Apache 2.0 license as described in the file LICENSE.\n"
            "Authors: Robert Joseph George\n-/\n"
            "import BridgeGeneralEntry\n"
            + "".join(f"import LeanCodegenEntryCertificate.{cert_file(crows[m])}\n" for m in ms)
            + "\n/-!\n# The export of the Box at every certify row with an entry certificate\n\n"
            + wrapped + "\n-/\n\nnamespace BridgeReleaseBox\n\n"
            + probe_theorem(crows, frag, calls) + "\n"
            "end BridgeReleaseBox\n")  # a t4 set's: render_set_probe


def render_set_probe(crows, ms, none, frag, calls, rows):
    """S/release/BoxProbe.lean of a t4 set S: the Lean side of the ONE export of
    the set's rows, a probe separate from the certify set's (see the usage)."""
    d, q = SETS[SET]["dir"], SETS[SET]["quarter"]
    sounds = ([f"`BridgeGeneralEntry.Entry.check_sound` (audit/bridge/compose/GeneralEntryStatement.lean at the "
               f"quarter's tree: every entry and certificate of the fragment form; its type names `Entry.check`)"]
              if frag else []) + \
             ([f"`LeanCodegen.EndToEnd.EntryCheck.Calls.check_sound` (LeanCodegen/EndToEnd/EntryCheck/Calls.lean: "
               f"every entry and certificate of the calls form; its type names `Calls.check`)"] if calls else [])
    doc = (f"Generated by audit/bridge/certify/params/rowgen.py regen "
           f"from the {d} table rowgen/{d}/entries.txt (rowgen.py's row set {d}, the quarter {q} of "
           f"measure/t4.txt) and the forms of its rows' entry certificates that measure/t4.txt and "
           f"measure/t4-entry.txt record (set_form); `rowgen.py regen-check` compares it byte for byte. A probe "
           f"SEPARATE from the certify set's params/release/BoxProbe.lean, whose text and closure it leaves "
           f"unchanged. `box` is a theorem of type `True` whose proof closure is {' and '.join(sounds)} and the "
           f"certificate of each row below, in the table's order, each in the list of its form. Its export is "
           f"over the {q} bridge's step (the quarter's compose step, at which params/check-t4.sh checks the "
           f"rows' ReleaseRow_<M>.v), as the module `BridgeReleaseBox` with `BridgeGeneralEntry` that step's "
           f"module, into the Rocq module {BOX_IMPORT}, which each params/{d}/release/ReleaseBox_<M>.v requires. "
           + certs_doc() + " No definition or theorem but `box`. "
           f"Rows ({len(ms)} of the {len(crows)} of the table): {rows}. "
           + (f"Without an entry certificate: {', '.join(none)}." if none else "Every row has one."))
    wrapped = "\n".join(textwrap.wrap(doc, 100, break_on_hyphens=False, break_long_words=False))
    return ("/-\nCopyright (c) 2026 Robert Joseph George. All rights reserved.\n"
            "Released under Apache 2.0 license as described in the file LICENSE.\n"
            "Authors: Robert Joseph George\n-/\n"
            "import BridgeGeneralEntry\n"
            + "".join(f"import LeanCodegenEntryCertificate.{cert_file(crows[m])}\n" for m in ms)
            + f"\n/-!\n# The export of the Box at every row of the row set {d} (the quarter {q} of measure/t4.txt)\n\n"
            + wrapped + "\n-/\n\nnamespace BridgeReleaseBox\n\n"
            + probe_theorem(crows, frag, calls) + "\n"
            "end BridgeReleaseBox\n")


def certs_doc():
    """The set probe's sentences on the set's certificate files: where they are and
    their provenance when they are in the repository."""
    if not SETS[SET].get("repo"):
        return (f"The certificate files ({SETS[SET]['certs']}; module LeanCodegenEntryCertificate.<F>, F the "
                f"row's function with '.' as _2e_) are not in the repository: params/box-export.sh exports this "
                f"probe with BOX_SET={SET} from a directory of them (BOX_CERT_DIR) at the quarter's library "
                f"(BOX_LEAN_PATH) and bridge (C4_BRIDGE).")
    repo = SETS[SET]["repo"]
    return (f"The certificate files (module LeanCodegenEntryCertificate.<F>, F the row's function with '.' as "
            f"_2e_) are in the repository, at audit/bridge/certify/{repo_dir(repo)}/<F>.lean. "
            + repo_text(repo, False) + f" params/box-export.sh exports this probe with BOX_SET={SET} from that "
            f"directory (BOX_CERT_DIR, by default `ROWGEN_SET={SET} rowgen.py cert-dir`) at the quarter's library "
            f"(BOX_LEAN_PATH) and bridge (C4_BRIDGE).")


def probe_theorem(crows, frag, calls):
    """BoxProbe.lean's `box`: per form with a row, the form's soundness theorem and the list of its
    rows' certificates (the fragment form first), as arguments of one function to True."""
    parts = [(frag, "fragment", "LeanCodegen.EndToEnd.EntryCheck.Certificate", "@BridgeGeneralEntry.Entry.check_sound"),
             (calls, "calls", "LeanCodegen.EndToEnd.EntryCheck.Calls.Certificate",
              "@LeanCodegen.EndToEnd.EntryCheck.Calls.check_sound")]
    parts = [x for x in parts if x[0]]
    binders = "\n".join(f"      ({form} : Prop) (_ : {form}) (_ : List {ctype})" for _, form, ctype, _ in parts)
    args = "".join(f"\n    _ {sound}\n    [" + ",\n     ".join(cert_names(crows[m])[0] for m in ms) + "]"
                   for ms, _, _, sound in parts)
    return ("/-- The theorem whose proof closure is the soundness theorems' of the forms of the rows'\n"
            "entry certificates (`BridgeGeneralEntry.Entry.check_sound`, `EntryCheck.Calls.check_sound`)\n"
            "and the rows' entry certificates'. -/\n"
            "theorem box : True :=\n"
            "  (fun\n" + binders + " => trivial)" + args + "\n")


WITNESS_FILE = "Witness.v"


def render_witness(rows, crows):
    """release/Witness.v: the release theorem of every certify row of the table at its certified assembly,
    with the simulation proof and the equation it composes, each a Check (see the usage)."""
    ms, missing = release_rows(rows, crows)
    if missing:
        sys.exit(missing_msg(missing[0]))
    if not ms:
        sys.exit(f"rowgen: no row in {ENTRIES}")
    for m in ms:
        c = crows[m]
        if c["const"] != f"BridgeCertifyEntry.{m}" or c["x"] != f"{m}Wrap":
            sys.exit(f"rowgen: {m}: the row of {ENTRIES} names {c['const']} and {c['x']}, not BridgeCertifyEntry.{m}")
    out = [SPDX + """(* audit/bridge/certify/params/release/Witness.v: generated by audit/bridge/certify/params/rowgen.py witness from
   certify's table audit/bridge/certify/entries.txt (every row of it, in its order) and
   each row's recorded line of rowgen/rows.txt, ONE file over every such row; params/check-c4link.sh compiles it (logical name CertLink) after each row's ReleaseRow_<M>.v,
   and rowgen.py release-check compares it with the generator's text.  It
   lists, at every row, the theorem about the assembly that audit/bridge/certify/artifact.sh checks.
   THE RELEASE THEOREM OF EACH ROW AT ITS CERTIFIED ASSEMBLY, AND WHAT IT COMPOSES.  At each row M (its
   program <M>Wrap, c4.sh's E Compare<M>Wrap.E, asm13 := RowVal_M.asm13), four Checks, each of a constant
   that is Qed elsewhere, at its type written out:
   1. the row's theorem, ReleaseRow_M.<tag>_release_row (params/release/ReleaseRow_M.v): Box Runs of the
      row's entry and Archi.win64 = false give that asm13 terminates with E0 and the row's value and has
      no other behaviour.  Its proof is the row's instance of ONE theorem over every program,
      ReleaseMake.ReleaseAt(P, AB).release_at (params/release/ReleaseMake.v), at
      ReleaseRow_M.RA := ReleaseAt Endpoint_M.Row Endpoint_M.RowAB (the recorder's Parameters and the
      AsmBridge instance whose CA.M is Make(Row)'s RowC), its recorded win64 = false by eq_refl, the
      row's Lean Entry, its programs and its five Rocq checks, and 3. as Make(Row)'s checker's answer;
   2. link 2 at the row, the same functor's link2_at at RA: at every (E, asm13) that RowC's compiler
      accepts, CompCert's own proof at RowC's compiler (AsmBridge.v's stock_correct: ClightAt's
      transf_clight_program_correct, then the step agreement) gives, at Archi.win64 = false, a forward
      simulation from Clight.semantics1 E to CompCert's Asm.semantics asm13;
   3. RowC's equation at E: RowCClight_M.clight_asm_eq carried to E by CompareEq_M.compare_eq_M
      (<M>Wrap.prog = Compare<M>Wrap.E, by reflexivity), RowC.Compiler.transf_clight_program
      Compare<M>Wrap.E = OK asm13.  RowC is Make(Row): CompCert's compiler at the row's recorded answers
      of its 24 Parameters, with Make(Row)'s transparent copies of the five sealed solvers.  This is not
      an equation of CompCert's own Compiler.transf_clight_program;
   4. the row's composed theorem, ReleaseRow_M.<tag>_release_checked:
      the row's instance RA of ReleaseMake.ReleaseAt(P, AB).release_checked, ONE theorem over every
      program, at R := eq_refl, the row's entry, programs and five checks and 3.: at every Certificate
      type, Bool check on Lean Entries and soundness theorem check_sound over every entry (the Rocq
      statements of Lean's BridgeGeneralEntry.Entry.check and Entry.check_sound,
      audit/bridge/compose/GeneralEntryStatement.lean), every certificate c whose check at the
      row's entry is true, and Archi.win64 = false, asm13 terminates with E0 and the row's value and has
      no other behaviour.  Certificate, check, check_sound, c and that answer are link 3 at the row, the
      row's Box, OPEN (at every row: the import of check_sound's closure does not pass yet); W is TRUST.
   The equation at CompCert's own compiler, Compiler.transf_clight_program Compare<M>Wrap.E = OK asm13 (the
   premise of FrontendEntry.entry_compiled and of c5's <tag>_entry_compiled), is OPEN at every row and is
   not pursued.  No line of this file states or uses it.
   The tie from asm13 to the shipped assembly is outside Rocq.  audit/bridge/certify/artifact.sh extracts
   asm13 (Asm13.asm13_M = RowVal_M.asm13, Qed) and checks that the pinned ccomp's .s on the row's C program
   is, byte for byte, asm13 printed the way ccomp prints its own result (PrintAsm.print_program of
   Asmexpand.expand_program); its negative tests change one instruction and one operand.  The printer,
   the assembler and the linker, that binding, and Archi.win64 = false are trusted items (docs/TRUST.md).
   The Print Assumptions of 1., which covers 2. and 3., is check-c4link.sh's fail-mode check of
   ReleaseRow_M.v, that of 4. its fail-mode check of PA_ReleaseRow_M_checked.v; check-c4link.sh also
   checks ReleaseAt's three theorems at Stock (ReleaseAtStock). *)
From compcert Require Import Coqlib Errors Smallstep Behaviors.
From compcert Require Clight Asm Archi Events Integers.
From LeanImport Require Lean.
Require Bridge.ImportStep Bridge.EvalExpr.
"""]
    for m in ms:
        out.append(f"From Frontend Require Compare{crows[m]['x']}.\n")
    for m in ms:
        out.append(f"From LeanCodegenParams Require Endpoint_{m} RowVal_{m} RowCClight_{m}.\n")
    for m in ms:
        out.append(f"From CertLink Require CompareEq_{m} ReleaseRow_{m}.\n")
    for m in ms:
        c = crows[m]
        x, a, v = c["x"], f"RowVal_{m}.asm13", c["value_text"]
        e = f"Frontend.Compare{x}.E"
        word = f"Terminates Events.E0 (Integers.Int.repr {v})"
        rc = f"Endpoint_{m}.RowC.Compiler.transf_clight_program"
        out.append(f"""
(** row {m} ({c['module']} {c['function']}, {c['value']}) *)
Check (ReleaseRow_{m}.{c['tag']}_release_row :
  Bridge.EvalExpr.Box Bridge.ImportStep.{c['const'].replace('.', '_')}_Runs ->
  Archi.win64 = false ->
  program_behaves (Asm.semantics {a}) ({word}) /\\
  (forall beh, program_behaves (Asm.semantics {a}) beh -> beh = {word})).
Check (ReleaseRow_{m}.RA.link2_at :
  Endpoint_{m}.Row.win64 = false -> Archi.win64 = false ->
  forall E asm13, {rc} E = OK asm13 ->
  forward_simulation (Clight.semantics1 E) (Asm.semantics asm13)).
Check (eq_rect _ (fun p => {rc} p = OK {a})
    RowCClight_{m}.clight_asm_eq _ CompareEq_{m}.compare_eq_{m} :
  {rc} {e} = OK {a}).
Check (ReleaseRow_{m}.{c['tag']}_release_checked :
  forall (Certificate : Type)
    (check : Bridge.ImportStep.BridgeGeneralEntry_Entry -> Certificate -> Bridge.ImportStep.Bool),
  (forall (e : Bridge.ImportStep.BridgeGeneralEntry_Entry) (c : Certificate),
     LeanImport.Lean.eq (check e c) Bridge.ImportStep.Bool_true ->
     Bridge.ImportStep.BridgeGeneralEntry_Entry_Runs e) ->
  forall c : Certificate,
  LeanImport.Lean.eq (check Bridge.ImportStep.{c['const'].replace('.', '_')} c) Bridge.ImportStep.Bool_true ->
  Archi.win64 = false ->
  program_behaves (Asm.semantics {a}) ({word}) /\\
  (forall beh, program_behaves (Asm.semantics {a}) beh -> beh = {word})).
""")
    return set_text("".join(out))


# the Make(Row) instances of rowgen.py at that params/at/ holds (check-at.sh compiles them): M TAG FUNCTOR LOGICAL
AT_INSTANCES = [("WrapOf", "W", "Bridge.WrapOfBridge.WrapOfBridge", "Bridge")]
# the files of rows/, release/ and at/ that no generator writes (written by hand, checked elsewhere)
HAND = {"release": ["ReleaseMake.v", "ReleaseH_Certify5_identity.v"], "at": ["WrapOfRow.v", "WrapOfRowC.v"]}
REGEN_DIRS = ["rows", "release", "at"]


def set_names():
    """The row sets regen and regen-check cover: ROWGEN_SET's alone when it is set, else every set."""
    return [SET] if os.environ.get("ROWGEN_SET") else list(SETS)


def set_subdirs(name):
    """The generated subdirectories of a set: the certify set's REGEN_DIRS, another set's rows and release."""
    return REGEN_DIRS if name == "certify" else ["rows", "release"]


def regen_sets():
    """Every generated file of the sets of set_names(), {path: text}: with ROWGEN_SET=S set S's alone
    under rows/ and release/, else the certify set's under rows/, release/, at/ and set S's under
    S/rows/, S/release/ (see the usage); exit when a set's substitution applies to none of its files."""
    out = {}
    for name in set_names():
        prev = use_set(name)
        try:
            files = regen(table(), certify_rows())
        finally:
            restore_set(prev)
        for old, _ in SETS[name]["subst"]:
            if not HITS.get((name, old)):
                sys.exit(f"rowgen: row set {name}: the substitution of {old[:60]!r} applies to no file")
        for form, subs in SETS[name].get("box_subst", {}).items():
            for old, _ in subs:
                if HITS.get((name, "box", form)) and not HITS.get((name, "box", form, old)):
                    sys.exit(f"rowgen: row set {name}: the Box substitution of {old[:60]!r} applies to no {form}-form file")
                if not HITS.get((name, "box", form)) and old not in open(BOX_TEMPLATES[form]).read():
                    sys.exit(f"rowgen: row set {name}: the Box substitution of {old[:60]!r} is not in {BOX_TEMPLATES[form]}")
        pre = "" if os.environ.get("ROWGEN_SET") else SETS[name]["dir"]
        out.update({os.path.join(pre, f): t for f, t in files.items()})
    return out


def regen_dirs():
    """The compared directories of regen_sets' files, [(dir, HAND names)] (HAND: the certify set's)."""
    one = bool(os.environ.get("ROWGEN_SET"))
    return [(os.path.join("" if one else SETS[n]["dir"], sub), HAND.get(sub, []) if n == "certify" else [])
            for n in set_names() for sub in set_subdirs(n)]


def regen(rows, crows):
    """Every generated file of the current set, {subdir/name: text} (see the usage)."""
    out = {}
    for m, r in rows.items():
        for f, s in render(m, r).items():
            out[f"rows/{f}"] = s
    ms, missing = release_rows(rows, crows)
    if missing:
        sys.exit(missing_msg(missing[0]))
    for m in ms:
        out[f"release/ReleaseRow_{m}.v"] = render_release(m, crows)
    if ms:
        out[f"release/{WITNESS_FILE}"] = render_witness(rows, crows)
    for m in box_rows(crows):
        out[f"release/ReleaseBox_{m}.v"] = render_box(m, crows)
    if box_rows(crows):
        out[f"release/{BOX_PROBE}"] = render_box_probe(crows)
    for m, tag, functor, logical in AT_INSTANCES:
        if m in rows:
            for f, s in render_at(m, rows[m], tag, functor, logical).items():
                out[f"at/{f}"] = s
    return out


def write_regen(d, files):
    for sub, _ in regen_dirs():
        os.makedirs(os.path.join(d, sub), exist_ok=True)
    for f, s in files.items():
        open(os.path.join(d, f), "w").write(s)


def regen_check(d, work):
    """regen into work, then diff -r with d's rows/, release/ and at/ but HAND: (diff lines, counts)."""
    import subprocess
    files = regen_sets()
    write_regen(work, files)
    lines, counts = [], {}
    for sub, hand in regen_dirs():
        counts[sub] = sum(1 for f in files if f.startswith(sub + "/"))
        x = [a for n in hand for a in ("-x", n)]
        r = subprocess.run(["diff", "-r"] + x + [os.path.join(work, sub), os.path.join(d, sub)],
                           capture_output=True, text=True)
        if r.returncode not in (0, 1):
            sys.exit(f"rowgen: diff -r {work}/{sub} {d}/{sub}: exit {r.returncode}: {r.stderr.strip()}")
        lines += r.stdout.splitlines()
    return lines, counts


def main(a):
    rows = table()
    if len(a) == 4 and a[0] == "attempt-record":
        print(attempt_record(a[1], a[2], a[3]))
        return 0
    if len(a) == 2 and a[0] == "regen":
        files = regen_sets()
        write_regen(a[1], files)
        print(f"rowgen: regen: {len(files)} files in {a[1]} ("
              + ", ".join(f"{sub}/ {sum(1 for f in files if f.startswith(sub + '/'))}" for sub, _ in regen_dirs()) + ")")
        return 0
    if a and a[0] == "regen-check" and len(a) <= 4:
        b, work = a[1:], None
        if b[:1] == ["--work"] and len(b) >= 2:
            work, b = b[1], b[2:]
        if len(b) <= 1 and "--work" not in b:
            import shutil, tempfile
            d = os.path.abspath(b[0]) if b else os.path.join(HERE, SETS[SET]["dir"]) if os.environ.get("ROWGEN_SET") else HERE
            tmp = work is None
            if tmp:
                work = tempfile.mkdtemp(prefix="rowgen-regen.")
            else:
                if os.path.exists(work):
                    shutil.rmtree(work)
                os.makedirs(work)
            try:
                lines, counts = regen_check(d, work)
            finally:
                if tmp:
                    shutil.rmtree(work)
            for ln in lines[:40]:
                print(ln[:300])
            told = []
            for name in set_names():
                prev = use_set(name)
                try:
                    cr = certify_rows()
                    told.append(f"set {name}: {len(table())} rows of {os.path.relpath(TABLE, HERE)}, {len(cr)} of "
                                f"{os.path.relpath(ENTRIES, HERE)}")
                    more = source_rows(cr)
                    if more:
                        told.append(f"set {name}: rows of {os.path.relpath(SETS[name]['source'], HERE)} composed with an "
                                    f"entry certificate, not in the set (no recorded line yet): {' '.join(more)}")
                finally:
                    restore_set(prev)
            for q, ts in sorted(unset_quarters().items()):
                told.append(f"quarter {q} of {os.path.relpath(T4_SOURCE, HERE)}: {len(ts)} rows composed with an entry "
                            f"certificate, no row set: {' '.join(ts)}")
            print(f"rowgen: regenerate, diff: {len(lines)} lines ({', '.join(f'{sub}/ {n} generated files' for sub, n in counts.items())}"
                  f"; hand-written, not compared: {', '.join(f'{sub}/{n}' for sub, ns in regen_dirs() for n in ns) or 'none'}; "
                  + "; ".join(told) + ")")
            return 1 if lines else 0
    if len(a) == 3 and a[0] == "release":
        m, d = a[1], a[2]
        if m not in rows:
            sys.exit(f"rowgen: no row {m} in {TABLE}")
        os.makedirs(d, exist_ok=True)
        open(os.path.join(d, f"ReleaseRow_{m}.v"), "w").write(render_release(m, certify_rows()))
        print(f"rowgen: row {m}: {d}/ReleaseRow_{m}.v")
        return 0
    if len(a) in (1, 2) and a[0] == "release-check":
        d = a[1] if len(a) == 2 else RELEASE_DIR
        crows, bad, want = certify_rows(), 0, set()
        ms, missing = release_rows(rows, crows)
        for m in rows:
            if m not in crows:
                print(f"rowgen: row {m}: not a certify row of {ENTRIES}, no release application")
        for m in ms:
            if m in missing:
                print(missing_msg(m))
                bad += 1
                continue
            f = f"ReleaseRow_{m}.v"
            want.add(f)
            p = os.path.join(d, f)
            if not os.path.exists(p) or open(p).read() != render_release(m, crows):
                print(f"rowgen: {f}: {'missing' if not os.path.exists(p) else 'differs from the generator'}")
                bad += 1
        bms, bbad = [m for m in box_rows(crows) if m not in missing], 0
        for m in bms:
            f = f"ReleaseBox_{m}.v"
            want.add(f)
            p = os.path.join(d, f)
            if not os.path.exists(p) or open(p).read() != render_box(m, crows):
                print(f"rowgen: {f}: {'missing' if not os.path.exists(p) else 'differs from the generator'}")
                bbad += 1
        extra = sorted(f for f in (os.listdir(d) if os.path.isdir(d) else [])
                       if f.startswith(("ReleaseRow_", "ReleaseBox_")) and f.endswith(".v") and f not in want)
        for f in extra:
            print(f"rowgen: {f}: no row of the table generates it")
        print(f"rowgen: release: {len(ms)} row(s) of {table_word()} ({' '.join(ms)}): "
              f"{bad} differ, {len(extra)} extra")
        p = os.path.join(d, BOX_PROBE)
        if bms and (not os.path.exists(p) or open(p).read() != render_box_probe(crows)):
            print(f"rowgen: {BOX_PROBE}: {'missing' if not os.path.exists(p) else 'differs from the generator'}")
            bbad += 1
        print(f"rowgen: release: ReleaseBox: {len(bms)} row(s) with an entry certificate "
              f"({' '.join(m + ('(calls)' if cert_form(crows[m]) == 'calls' else '') for m in bms)}) and "
              f"{BOX_PROBE}: {bbad} differ" if SETS[SET]["box"] else
              f"rowgen: release: ReleaseBox: none (row set {SET} has no Box files)")
        bad += bbad
        p = os.path.join(d, WITNESS_FILE)
        wbad = bool(missing) or not os.path.exists(p) or open(p).read() != render_witness(rows, crows)
        print(f"rowgen: release: {WITNESS_FILE}: "
              f"{('missing' if not os.path.exists(p) else 'not generated (a row lacks its rows.txt line)' if missing else 'differs from the generator') if wbad else 'the generator text'} "
              f"({len(ms)} row(s) of {table_word()})")
        return 1 if bad or extra or wbad else 0
    if len(a) in (1, 2) and a[0] == "witness":
        d = a[1] if len(a) == 2 else RELEASE_DIR
        os.makedirs(d, exist_ok=True)
        crows = certify_rows()
        open(os.path.join(d, WITNESS_FILE), "w").write(render_witness(rows, crows))
        print(f"rowgen: witness: {d}/{WITNESS_FILE}, {len(crows)} row(s) of {table_word()}")
        return 0
    if len(a) in (1, 2) and a[0] == "rows" and (len(a) == 1 or a[1] == "--artifact"):
        crows = certify_rows()
        ms, missing = release_rows(rows, crows)
        for m in missing:
            print(missing_msg(m), file=sys.stderr)
        if missing or not ms:
            return 1
        print(" ".join(ms + ([m for m in rows if m not in crows] if len(a) == 2 else [])))
        return 0
    if a == ["cert-dir"]:
        d = set_cert_dir()
        if d is None:
            print(f"rowgen: set {SET}: its certificate files are not in the repository ({SETS[SET]['certs']})", file=sys.stderr)
            return 1
        if SETS[SET]["source"] is not None:
            box_rows(certify_rows())  # set_certs_check
        print(os.path.dirname(d))
        return 0
    if a == ["box-rows"]:
        crows = certify_rows()
        bms = box_rows(crows)
        for m, c in crows.items():
            # "-": a set without Box files (see the usage), "none": no entry certificate; else the
            # certificate file and its form (cert_form)
            print(m, f"{cert_file(c)} {cert_form(c)}" if m in bms else "-" if not SETS[SET]["box"] else "none")
        return 0
    if len(a) == 6 and a[0] == "at":
        m, d = a[1], a[2]
        if m not in rows:
            sys.exit(f"rowgen: no row {m} in {TABLE}")
        os.makedirs(d, exist_ok=True)
        out = render_at(m, rows[m], a[3], a[4], a[5])
        for f, s in out.items():
            open(os.path.join(d, f), "w").write(s)
        print(f"rowgen: row {m} at {a[4]}(Row).M: {len(out)} files in {d}: {' '.join(sorted(out))}")
        return 0
    if len(a) in (3, 5) and a[0] == "gen" and (len(a) == 3 or a[3] == "--rec"):
        m, d = a[1], a[2]
        r = from_rec(a[4]) if len(a) == 5 else rows.get(m)
        if r is None:
            sys.exit(f"rowgen: no row {m} in {TABLE}")
        os.makedirs(d, exist_ok=True)
        for f, s in render(m, r).items():
            open(os.path.join(d, f), "w").write(s)
        print(f"rowgen: row {m}: {len(templates())} files in {d} ({line(m, r)})")
        return 0
    if len(a) == 3 and a[0] == "line":
        print(line(a[1], from_rec(a[2])))
        return 0
    if len(a) == 3 and a[0] == "check-rec":
        got, want = line(a[1], from_rec(a[2])), line(a[1], rows[a[1]]) if a[1] in rows else None
        if got != want:
            print(f"rowgen: row {a[1]}: the record gives `{got}`, the table has `{want}`")
            return 1
        print(f"rowgen: row {a[1]}: the table's line is the record's ({got})")
        return 0
    if len(a) in (1, 2) and a[0] == "check":
        d = a[1] if len(a) == 2 else os.path.join(HERE, SETS[SET]["dir"], "rows")
        bad, want = 0, set()
        for m, r in rows.items():
            for f, s in render(m, r).items():
                want.add(f)
                p = os.path.join(d, f)
                if not os.path.exists(p) or open(p).read() != s:
                    print(f"rowgen: {f}: {'missing' if not os.path.exists(p) else 'differs from the generator'}")
                    bad += 1
        extra = sorted(f for f in os.listdir(d) if f.endswith(".v") and f not in want)
        for f in extra:
            print(f"rowgen: {f}: no row of the table generates it")
        print(f"rowgen: {len(rows)} row(s) ({' '.join(rows)}), {len(templates())} templates, "
              f"{len(rows) * len(templates())} files: {bad} differ, {len(extra)} extra")
        return 1 if bad or extra else 0
    print(__doc__.split("\n\n")[1], file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
