#!/usr/bin/env python3
# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Authors: Robert Joseph George
"""The release record of `certify --bridge` (README.md here, "The release record"; ADM).

    python3 audit/bridge/certify/release.py [--entries <table>] [--c4 <dir>] [--certify <dir>]
        [--bridge <dir>] [--lake <dir>] [--trusted <list>]... [--generate <dir> | --apply <dir>]
        [--out <file>] [--witness <dir>] [--witness-trusted <list>]

For every row of certify's table (`--entries`, default audit/bridge/certify/entries.txt: module,
function, Lean Entry constant BridgeCertifyEntry.<S>, C call, expected int) it reads, from the
files that the Lean and Rocq pipelines already write, what is checked of the assembly
theorem `FrontendEntry.entry_compiled` (compose/FrontendEntry.v) at the row.  The row's theorem
is <tag>_entry_compiled of <c4>/Compiled<X>_<fid>.v (audit/bridge/frontend/c5.sh's row mode;
X = <S>Wrap, fid the function with every byte but [A-Za-z0-9_] as `_`, tag = X with a lower-case
first letter, `_`, fid): FrontendEntry.entry_compiled applied at the row's five Rocq checks, a
conditional theorem with two premises, `Box (Entry.Runs entry)` and the compilation equation
`Compiler.transf_clight_program Compare<X>.E = OK tp`.  Each row line keeps one column per item:

  runs         "Lean proof checked and bound to the Rocq premise; the premise itself remains a
               hypothesis of the Rocq theorem" when both halves below hold.  The Lean run
               theorem: `BridgeCertifyEntry.<S>_runs : <S>_Runs`, with the statement constant
               `def <S>_Runs : Prop := <S>.Runs`, of
               build/bridge/certify/entries/BridgeCertifyEntries.lean (generate.py), compiled to
               <certify>/compose/lit/BridgeCertifyEntries.olean by compose.sh's one command
               `evidence.py run`, whose log
               <certify>/compose/log/lean-BridgeCertifyEntries.log ends with its evidence block:
               the sha256 of the source, and of the artifact manifest of the module that it wrote
               and of every module of the import closure that Lean loaded (evidence.py,
               olean.py's manifest, every file that Lean 4.35's importModules reads
               for a module: its .olean, its .olean.server and .olean.private when it is a
               `module` file, its .ir.sig and .ir when the .ir.sig exists).  evidence.verify recomputes each
               from the files that the record reads (the root lit as <certify>/compose/lit,
               certify as <certify>/lean, lake as --lake, default .lake/build/lib/lean, the
               toolchain at its recorded directory); a log without the block, edited after it, or
               a file whose hash differs is stale evidence, "Lean run theorem not checked" (no
               mtime is compared); then its `#print axioms` in that log within propext,
               Classical.choice and Quot.sound.  The binding:
               compose.sh's one command `evidence.py bind` exported the theorem alone from that
               .olean and ran audit/bridge/scripts/bind_statement.py --list on the pairs of
               <certify>/rocq/bind.txt (the type of <S>_runs is the constant <S>_Runs, and the
               closure of <S>_Runs is the same, declaration for declaration, in that proof export
               and in <bridge>/out/step.ndjson, the export that Bridge.ImportStep imports, by the
               checker over both exports, not by text), and its log
               <certify>/compose/log/bind-certify.log ends with its evidence block (the sha256 of
               step.ndjson, of each module's artifact manifest and of each proof export).
               Both logs record the search path that their tool
               ran with (the Lean run's printed by its #eval, the exporter's set by evidence.py
               bind itself).  evidence.verify checks that each hashed import is the file that
               Lean's resolution rule gives its module over the Lean run's search path now (a
               same-named .olean earlier in the path, a shadowed module, is stale evidence), and
               that the hashed imports are the transitive import closure of the .olean's header
               imports, read recursively (olean.py; not the #eval's word).
               evidence.verify_bind recomputes the step and the artifact manifests of the .olean
               files now, and over the exporter's recorded search path each exported module and
               each module of its transitive closure resolves to the same file, with the same
               artifact manifest, as in the Lean run's evidence; a missing, edited or stale block, a shadowed module, or pairs
               other than bind.txt's, is "Rocq run premise not bound".  The release application states its
               premise as that imported constant, `Box Bridge.ImportStep.BridgeCertifyEntry_<S>_Runs`
               (Rocq converts it to entry_compiled's `Box (Entry.Runs entry)` by unfolding); the
               Lean proof is not imported, so the premise stays a hypothesis of the Rocq theorem
               and the assembly theorem keeps Box Runs among its open premises;
  Rocq checks  the five other premises of entry_compiled, `FrontendEntry.entry_check_b entry =
               true` (entry_check), `FrontendEntry.entry_chain_b entry Compare<X>.E_all = true`
               (chain), `Frontend.Tags.check_tags Compare<X>.rn_pairs Compare<X>.E_all
               Compare<X>.E_rn = true` (tags), `Frontend.Globals.check_rn Compare<X>.rn_pairs
               Compare<X>.E_rn Compare<X>.E = true` (rn), `Inject.side_b Compare<X>.E_rn
               Compare<X>.E_rn && TransportCheck.noext_b Compare<X>.E_rn = true` (noext): the
               lemmas <tag>_<premise> of <c4>/Entry<X>_<fid>.v, each closed by Qed (kernel
               checked: lazy or vm_compute, then reflexivity), in an Entry<X>_<fid>.vo with fresh
               inputs (below);
  conditional theorem  "checked" when Compiled<X>_<fid>.v applies FrontendEntry.entry_compiled
               at the five lemmas, its .vo has fresh inputs, and the raw Print Assumptions log
               <c4>/PA_Compiled<X>_<fid>_<tag>_entry_compiled.log (written from the
               PA_<same>.v of c5.sh's pa_row, not older than it or the .vo, with the Check output
               of the theorem), read now by audit/bridge/scripts/check_assumptions.py in fail
               mode (with the LOC_<same>.log of the import aliases when there is one, not older
               than the PA_ log), has no assumption outside the CURRENT allow-list: the
               --trusted files (default TRUSTED_ASSUMPTIONS or audit/bridge/compose/
               trusted-assumptions.txt, and audit/bridge/frontend/compiler-statement.txt) read at
               this run.  The summary assumptions-<same>.txt that c5.sh wrote is not read;
  compilation equation  "discharged by Compiles<X>_<fid>.<tag>_compiles" only when
               <c4>/Compiles<X>_<fid>.v has the theorem <tag>_compiles stating
               `Compiler.transf_clight_program Compare<X>.E = OK <the row's Asm program>` (the
               record prints that program), closed by Qed, no Admitted or axiom command in the
               file, its .vo with fresh inputs, and its PA_Compiles<X>_<fid>_<tag>_compiles.log
               rechecked as above; otherwise "open".  No step writes that file today
               (CompCert's compiler has Parameters, its oracles, so the equation is not a
               computation inside Rocq but an obligation of the compiled artifact, tracked apart
               from the proof; the checkable alternatives: README.md, "The compilation equation
               at a row");
  application the release application of the row, Release.Release<X>_<fid>.<tag>_release
               of <dir>/Release<X>_<fid>.v: FrontendEntry.entry_compiled applied at exactly the
               five lemmas of the Rocq checks column, with the Box Runs premise (the imported
               statement Bridge.ImportStep.BridgeCertifyEntry_<S>_Runs, bound to
               BridgeCertifyEntry.<S>_runs) and the compilation equation as its only hypotheses, and its conclusion at the row's int.  --generate
               <dir> writes that file for every row whose five Rocq checks are kernel-checked
               (and <dir>/rows.txt, one line `Release<X>_<fid> <tag>_release` per file) and
               prints which rows it generated; run.sh release compiles each file with c5.sh's
               options plus `-R <dir> Release`, and its PA_ and LOC_ files as c5.sh's pa_row does
               (in <dir>).  With --apply <dir> the column is "checked" when the file is the text
               that release.py generates now, its .vo has fresh inputs and its raw Print
               Assumptions log <dir>/PA_Release<X>_<fid>_<tag>_release.log, rechecked now, has no
               assumption outside the current allow-list (as the conditional theorem's);
               otherwise "fails" with the first reason (the first error of its .out, a stale
               input, an assumption outside the list, an edited or missing file).  A row whose
               five checks are not kernel-checked is "not generated"; without --apply the column
               is "not run";
  assembly theorem  "every premise discharged" only when the conditional theorem is checked and
               both premises are discharged, each with the name of its proof; otherwise
               "conditional" with its open premises.

Fresh inputs of a .vo: the .vo, and the .glob that `rocq compile` writes beside it, are not older
than the .v; the .glob's DIGEST is the MD5 of the .v as it is now and its module line is the
file's logical name; and no input is missing or newer than the .vo.  The inputs are the
libraries that the file's Require commands loaded, as Rocq resolved them (the `lib` lines of the
.glob; the Require commands of a Loaded file are dumped in the loading file's .glob), and the
files that its `Load` and `Lean Import` commands read (relative to its directory; with those of
the Loaded files; an input not named by a string is a problem).  A library resolves as c5.sh's
options say: Frontend.<P> to <c4>/<P>.vo and Bridge.<P> to <bridge>/<P>.vo (--bridge, default
<certify>/compose, the BRIDGE_BUILD of the certify rows) and Release.<P> to <dir>/<P>.vo (--apply),
each with fresh inputs in turn;
compcert.<dir>.<P>, Flocq.<P> and MenhirLib.<P> under COMPCERT_TREE, LeanImport.<P> under
LEAN_IMPORT/src, Corelib.<P> under OPAM_SWITCH_PREFIX/lib/coq/theories and any other root under
OPAM_SWITCH_PREFIX/lib/coq/user-contrib, which must exist and be not newer (the toolchain's, not
followed further).  A library that does not resolve (its variable unset, or an unknown root) is
a problem.  The Lean imports are the closure of the logged command, toolchain included (the runs
column).

When Entry<X>_<fid>.vo is missing or older than its .v, the record names the first premise that
fails: coqc stops at the first error, so it is the lemma around the line L of the first `File
"...Entry<X>_<fid>.v", line L` of Entry<X>_<fid>.out, the premises before it closed in that run
(no .vo) and those after it not checked; an error outside the five premises (the check
<tag>_main_void, the word lemma, the diagnostics) is "no premise fails, no .vo"; a .v not
compiled since it was written (no .out, or an older one), older than the table or with stale
inputs is "no premise checked"; the row is "not reached" when c5.sh wrote no Entry<X>_<fid>.v
(C0 exported no <S>Wrap) or the table names no Lean Entry constant.

Each lemma statement, the `Abbreviation entry` (Bridge.ImportStep.<the constant with `.` as
`_`>) and the word lemma (Integers.Int.repr <expected int>, the int in Rocq's syntax by
rocq_int: `(-1)` for -1) must be the row's; a difference, an
Admitted, an admit or an Axiom in the Entry or Compiles file, a Lean entry of another function,
unexpected Lean axioms (in a log whose evidence is fresh: a stale log is not counted) or a missing
--trusted file is an inconsistency of the inputs.

Output (stdout, and --out): one line per row, `release row <i> <S> (<module> <function>, <int>):
<status>; runs: ...; Rocq checks: ...; conditional theorem: ...; compilation equation: ...;
application: ...; assembly theorem: ...`, the status "conditional theorem checked" or what fails
first ("release application fails" when only the application fails); then the line `# release
(<table>, <c4>, <certify>, allow-list <files>): n certify rows; assembly theorem with every
premise discharged: k of n ...; conditional theorem <tag>_entry_compiled checked: j of n ...;
release application <tag>_release checked: a of n ...; Lean run theorem checked: ...; Lean
proof bound to the Rocq premise (the premise itself a hypothesis of the Rocq theorem): ...; five
Rocq checks kernel-checked: ...; compilation equation discharged: ...; rows with ...: m of n;
without them: ...; not reached: ...` (then `; refused (malformed rows, each alone): ...` when a
row is malformed).  A malformed row (fewer than five fields, an expected int that expected_int
refuses (the signed-result policy below; a numeral of more than ten digits is refused by its length
before any conversion), a constant that is no Lean name) is refused alone: its line is `release
row <i> - (<module> <function>, <the int as written, a field over 40 characters shortened to
`<first 12>...<last 4>[len=<n>]`>): refused: malformed row (<table>:<line>: <reason>); ...`,
nothing of it is read, and the other rows go on.  Exit 0 when every row has its
conditional theorem checked, its Lean run theorem checked and bound to its Rocq premise and its
five Rocq checks kernel-checked, and with --apply its release application checked (which does not
say that a premise is discharged: the count of the assembly theorem says it), 1 when some row
lacks one (a refused row among them), 3 (--apply) when the release application of a generated row
fails, 2 on an inconsistency or a table with no row (one line `# release: INCONSISTENT:
<reason>`).  --generate prints one line per generated file and `# release generate (<dir>): g of
n rows generated: ...; not generated (the five Rocq checks not kernel-checked): ...` (then `;
refused (malformed rows): ...`), and exits 0, or 2 on an inconsistency.
"""
import hashlib
import os
import re
import subprocess
import sys
import tempfile

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import evidence  # noqa: E402
from olean import OleanError, path_of as module_path  # noqa: E402

ROOT = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", ".."))
CHECK_ASSUMPTIONS = os.path.join(ROOT, "audit", "bridge", "scripts", "check_assumptions.py")
PREMISES = ["entry_check", "chain", "tags", "rn", "noext"]
LEAN_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
LAKE = os.path.join(ROOT, ".lake", "build", "lib", "lean")
COMPCERT_DIRS = ["lib", "common", "x86_64", "x86", "backend", "cfrontend", "driver", "cparser", "export"]
NOT_PROVED = r"\b(Admitted|admit|Axiom|Axioms|Parameter|Parameters|Hypothesis|Conjecture)\b"


def expected_statement(premise, x):
    c = f"Compare{x}"
    return {
        "entry_check": "FrontendEntry.entry_check_b entry = true",
        "chain": f"FrontendEntry.entry_chain_b entry {c}.E_all = true",
        "tags": f"Frontend.Tags.check_tags {c}.rn_pairs {c}.E_all {c}.E_rn = true",
        "rn": f"Frontend.Globals.check_rn {c}.rn_pairs {c}.E_rn {c}.E = true",
        "noext": f"Inject.side_b {c}.E_rn {c}.E_rn && TransportCheck.noext_b {c}.E_rn = true",
    }[premise]


def fid_of(function):
    """c5.sh's `printf %s "$f" | tr -c 'A-Za-z0-9_' _` (bytes)."""
    ok = set(b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789_")
    return "".join(chr(b) if b in ok else "_" for b in function.encode())


def squash(text):
    return " ".join(text.split())


def mtime(path):
    return os.stat(path).st_mtime if os.path.exists(path) else None


def read(path):
    with open(path, encoding="utf-8", errors="replace") as fh:
        return fh.read()


class Inconsistent(Exception):
    pass


# The expected int of a row: the one signed-result policy of release.py,
# c5.sh and tests/c5-wrong-row.sh (the two shell consumers through expected.py, its command line).
# `certify --bridge` prints the int as the SIGNED 32-bit value of the entry's word
# (LeanCodegenCertify/Bridge.lean, entryAtPoint: a word w : UInt32 of at least 2^31 is printed as
# -(2^32 - w)), so the one accepted form is the canonical signed decimal: `0`, or an optional `-`
# and a decimal numeral without leading zeros, in [-2^31, 2^31 - 1].  Rocq states it as
# `Integers.Int.repr <rocq_int>`, in parentheses when negative (`Integers.Int.repr (-1)`, a Z
# numeral by Int.repr's argument scope); the Rocq side's FrontendEntry.entry_word is Int.repr of the
# unsigned word (unsigned_word: the value modulo 2^32), equal to it by Integers.Int.eqm_samerepr.
# A canonical numeral of more than INT_DIGITS magnitude digits is outside the range (2^31 has ten), and
# it is refused by its length before any conversion: Python's int() refuses a decimal
# of more than 4300 digits with a ValueError (sys.get_int_max_str_digits), which read_table would have
# propagated past the per-row refusal and the handler of main, so one such field aborted every row.
INT_LOW, INT_HIGH = -2 ** 31, 2 ** 31 - 1
INT_DIGITS = 10
CANONICAL_INT = re.compile(r"0|-?[1-9][0-9]*")


def shown(text, most=40):
    """The field `text` as a reason or a release line prints it: whole up to `most` characters, else
    its first 12 and last 4 characters with its length, `999999999999...9999[len=5000]`, without white
    space (rows.py's RELEASE_ROW reads the int of a release line as one field; a 5000-digit field is
    not printed whole)."""
    text = text if isinstance(text, str) else repr(text)
    return text if len(text) <= most else f"{text[:12]}...{text[-4:]}[len={len(text)}]"


def expected_int(text):
    """(the value, None) of the expected int `text`, or (None, the reason it is refused).  Never
    raises: a numeral of more than INT_DIGITS magnitude digits is refused before the conversion, and a
    conversion failure is a refusal too."""
    if not isinstance(text, str) or not CANONICAL_INT.fullmatch(text):
        return None, (f"the expected int {shown(text)} is not a signed decimal numeral (0, or an optional - and a "
                      f"numeral without leading zeros)")
    digits = len(text) - text.startswith("-")
    if digits > INT_DIGITS:
        return None, (f"the expected int {shown(text)} is not in the signed 32-bit range [{INT_LOW}, {INT_HIGH}] "
                      f"({digits} digits, more than {INT_DIGITS}; refused before the conversion)")
    try:
        value = int(text)
    except ValueError as e:
        return None, f"the expected int {shown(text)} does not convert to an int ({shown(str(e), 120)})"
    if not INT_LOW <= value <= INT_HIGH:
        return None, (f"the expected int {text} is not in the signed 32-bit range [{INT_LOW}, {INT_HIGH}] "
                      f"(certify prints a word of at least 2^31 as its negative value)")
    return value, None


def rocq_int(value):
    """The value as Rocq writes it after Integers.Int.repr: `20`, `(-1)`."""
    return f"({value})" if value < 0 else f"{value}"


def unsigned_word(value):
    """The entry's word of the value: the value modulo 2^32."""
    return value % 2 ** 32


def read_table(path):
    """The rows of the table, in order.  A malformed row (fewer than five fields, an expected int
    that expected_int refuses, a constant that is no Lean name) is a row with the key "refused"
    (its reason), refused alone: the other rows go on."""
    rows = []
    with open(path, encoding="utf-8") as fh:
        for n, line in enumerate(fh, 1):
            if line.startswith("#") or not line.strip():
                continue
            f = line.split()
            row = {"line": n, "module": f[0], "function": f[1] if len(f) > 1 else "-",
                   "const": f[2] if len(f) > 2 else "-", "word": shown(f[-1]) if len(f) >= 5 else "-"}
            value, why = expected_int(f[-1]) if len(f) >= 5 else (None, "fewer than five fields")
            const = row["const"]
            if why is None and const != "-" and not re.fullmatch(r"[A-Za-z0-9_]+(\.[A-Za-z0-9_]+)*", const):
                why = f"{const} is not a Lean constant name"
            if why is not None:
                row["refused"] = f"{path}:{n}: {why}"
            else:
                row["value"] = value
            rows.append(row)
    return rows


def lemmas_of(text):
    """The `Lemma <name> : <statement>.` blocks of a generated Entry file: name -> (first line,
    statement with its white space squashed, the closing command Qed/Defined/Admitted or None, last line)."""
    out = {}
    starts = [(m.start(), m.group(1)) for m in re.finditer(r"^(?:Lemma|Theorem) ([A-Za-z0-9_']+)", text, re.M)]
    for i, (pos, name) in enumerate(starts):
        end = starts[i + 1][0] if i + 1 < len(starts) else len(text)
        block = text[pos:end]
        m = re.match(r"(?:Lemma|Theorem) [A-Za-z0-9_']+\s*:(.*?)\.\s*\n\s*Proof\.(.*)", block, re.S)
        if not m:
            continue
        closed = re.search(r"\b(Qed|Defined|Admitted)\.", m.group(2))
        last = pos + m.start(2) + (closed.end() if closed else len(m.group(2)))
        out[name] = (text.count("\n", 0, pos) + 1, squash(m.group(1)), closed.group(1) if closed else None,
                     text.count("\n", 0, last) + 1)
    return out


def uncommented(text):
    """The text without its (non-nested) comments."""
    return re.sub(r"\(\*.*?\*\)", " ", text, flags=re.S)


def first_error_line(out_text, vname):
    m = re.search(r'File "(?:\./)?' + re.escape(vname) + r'", line (\d+)', out_text)
    if m:
        return int(m.group(1))
    return None


def first_error_text(out_text):
    m = re.search(r"^Error:(.*)$", out_text, re.M)
    return squash(m.group(1))[:200] if m else (squash(out_text.splitlines()[-1])[:200] if out_text.strip() else "empty output")


def more(problems):
    return problems[0] + (f" (and {len(problems) - 1} more)" if len(problems) > 1 else "")


class Inputs:
    """The inputs of the .vo files of the rows (module docstring, "Fresh inputs"), each .vo checked once."""

    def __init__(self, c4, bridge, release=None, extra=()):
        env = os.environ
        tree, plugin, prefix = env.get("COMPCERT_TREE"), env.get("LEAN_IMPORT"), env.get("OPAM_SWITCH_PREFIX")
        self.unset = [n for n, val in (("COMPCERT_TREE", tree), ("LEAN_IMPORT", plugin), ("OPAM_SWITCH_PREFIX", prefix)) if not val]
        self.roots = [("Frontend", c4, True), ("Bridge", bridge, True)] + ([("Release", release, True)] if release else []) + [(p, d, True) for p, d in extra]
        if tree:
            self.roots += [(f"compcert.{d}", os.path.join(tree, d), False) for d in COMPCERT_DIRS]
            self.roots += [("Flocq", os.path.join(tree, "flocq"), False), ("MenhirLib", os.path.join(tree, "MenhirLib"), False)]
        if plugin:
            self.roots.append(("LeanImport", os.path.join(plugin, "src"), False))
        if prefix:
            self.roots.append(("Corelib", os.path.join(prefix, "lib", "coq", "theories"), False))
        self.contrib = os.path.join(prefix, "lib", "coq", "user-contrib") if prefix else None
        self.named = {"Frontend", "Bridge", "Release", "compcert", "Flocq", "MenhirLib", "LeanImport", "Corelib"} | {p for p, _ in extra}
        self.memo = {}

    def resolve(self, lib):
        """(the .vo of the library `lib`, whether it is the pipeline's), or None."""
        hits = [(p, d, own) for p, d, own in self.roots if lib.startswith(p + ".")]
        if hits:
            p, d, own = max(hits, key=lambda h: len(h[0]))
        elif self.contrib and "." in lib and lib.split(".")[0] not in self.named:
            p, d, own = lib.split(".")[0], os.path.join(self.contrib, lib.split(".")[0]), False
        else:
            return None
        return os.path.join(d, *lib[len(p) + 1:].split(".")) + ".vo", own

    def check(self, v, logical):
        """The problems of the .vo of `v` (logical name `logical`) and its number of inputs."""
        key = os.path.normpath(v)
        if key not in self.memo:
            self.memo[key] = ([], 0)  # Rocq has no cyclic Require: a revisit is the same file
            problems, n = self._check(key, logical)
            # each problem once: a library that many paths reach (one unresolved library under every Require of
            # a closure) is not counted once per path (millions of copies at the witness directory without
            # the Rocq environment)
            self.memo[key] = (list(dict.fromkeys(problems)), n)
        return self.memo[key]

    def _check(self, v, logical):
        vo, glob = v + "o", v[:-2] + ".glob"
        if mtime(v) is None:
            return [f"no {v} (the source of {vo})"], 0
        if mtime(vo) is None or mtime(vo) < mtime(v):
            return [f"{vo} is missing or older than its .v"], 0
        if mtime(glob) is None or mtime(glob) < mtime(v):
            return [f"{glob} (the libraries its Require commands loaded) is missing or older than its .v"], 0
        gtext = read(glob)
        with open(v, "rb") as fh:
            digest = hashlib.md5(fh.read()).hexdigest()
        if not re.match(r"DIGEST " + digest + r"\n", gtext):
            return [f"{glob}: its DIGEST is not the MD5 of {v} ({digest}): the .vo is of another source"], 0
        if not re.search(r"^F" + re.escape(logical) + r"$", gtext, re.M):
            return [f"{glob}: the module is not {logical}"], 0
        problems, deps = [], []
        for lib in sorted(set(re.findall(r"^R\d+:\d+ (\S+) <> <> lib$", gtext, re.M))):
            r = self.resolve(lib)
            if r is None:
                problems.append(f"{vo}: its library {lib} does not resolve" +
                                (f" ({', '.join(self.unset)} unset)" if self.unset else ""))
                continue
            dep, own = r
            deps.append(dep)
            if own and mtime(dep) is not None:
                problems += self.check(dep[:-1], lib)[0]
        files, fproblems = loaded_files(v, set())
        problems += fproblems
        for dep in deps + files:
            if mtime(dep) is None:
                problems.append(f"{vo}: its input {dep} is missing")
            elif mtime(dep) > mtime(vo):
                problems.append(f"{vo} is older than its input {dep}")
        return problems, len(deps) + len(files)


def loaded_files(v, seen):
    """The files that the `Load` and `Lean Import` commands of `v` read, with those of the Loaded
    files: (paths, problems)."""
    out, problems = [], []
    text = uncommented(read(v))
    for m in re.finditer(r'(?:\A|\.)\s+(Load(?:\s+Verbose)?|Lean\s+Import)\s+("([^"]*)"|[^\s"]+)', text):
        if m.group(3) is None:
            problems.append(f"{v}: `{squash(m.group(0).lstrip('.'))}`: an input not named by a string")
            continue
        p = os.path.normpath(os.path.join(os.path.dirname(v), m.group(3)))
        load = m.group(1).startswith("Load")
        if load and not os.path.exists(p) and os.path.exists(p + ".v"):
            p += ".v"
        if p in seen:
            continue
        seen.add(p)
        out.append(p)
        if load and os.path.exists(p):
            sub, sp = loaded_files(p, seen)
            out += sub
            problems += sp
    return out, problems


def lean_runs(certify, s, function, cache):
    """The Lean run theorem of the row: (ok, text), or Inconsistent."""
    src = os.path.join(certify, "entries", "BridgeCertifyEntries.lean")
    lit = os.path.join(certify, "compose", "lit", "BridgeCertifyEntries.lean")
    olean = os.path.join(certify, "compose", "lit", "BridgeCertifyEntries.olean")
    log = os.path.join(certify, "compose", "log", "lean-BridgeCertifyEntries.log")
    if "src" not in cache:
        cache["src"] = read(src) if os.path.exists(src) else None
    text = cache["src"]
    if text is None:
        return False, f"Lean run theorem not reached: no {src} (run.sh rocq writes it)"
    d = re.search(r"^noncomputable def " + re.escape(s) + r" : BridgeGeneralEntry\.Entry :=\n(.*?)\n\n", text, re.M | re.S)
    st = re.search(r"^def " + re.escape(s + "_Runs") + r" : Prop := " + re.escape(s) + r"\.Runs$", text, re.M)
    t = re.search(r"^theorem " + re.escape(s + "_runs") + r" : " + re.escape(s + "_Runs") + r" :=", text, re.M)
    if not d or not st or not t:
        return False, (f"Lean run theorem not reached: {src} has no entry {s}, statement `def {s}_Runs : Prop := {s}.Runs` "
                       f"and theorem `{s}_runs : {s}_Runs`")
    if (function + ".codegen.bridge.input,") not in d.group(1):
        raise Inconsistent(f"{src}: the entry {s} is not that of {function}")
    line = text.count("\n", 0, t.start()) + 1
    where = f"BridgeCertifyEntry.{s}_runs ({src}:{line})"
    if not (os.path.exists(lit) and os.path.exists(olean) and os.path.exists(log)):
        return False, f"Lean run theorem not checked: {where}: no {lit}, its .olean or {log} (compose.sh's lean step did not run)"
    if read(lit) != text:
        raise Inconsistent(f"{lit} is not {src}")
    if "evidence" not in cache:
        cache["roots"] = {"lit": os.path.dirname(lit), "certify": os.path.join(certify, "lean"), "lake": cache.get("lake") or LAKE}
        cache["evidence"] = evidence.verify(log, lit, olean, cache["roots"])
    problems, rec = cache["evidence"]
    if problems:
        return False, (f"Lean run theorem not checked: {where}: stale evidence: {'; '.join(problems[:2])}"
                       + (f" (and {len(problems) - 2} more)" if len(problems) > 2 else ""))
    constant = f"BridgeCertifyEntry.{s}_runs"
    if constant not in rec["axioms"]:
        return False, f"Lean run theorem not checked: {where}: {log} has no evidence of its axioms (not a theorem of the logged command)"
    axioms = rec["axioms"][constant]
    if axioms is None:
        return False, f"Lean run theorem not checked: {where}: {log} prints no axioms of it"
    extra = [a for a in axioms if a not in LEAN_AXIOMS]
    if extra:
        raise Inconsistent(f"{log}: {constant} depends on {', '.join(extra)}")
    labels = ", ".join(f"{v} {k}" for k, v in sorted(rec["labels"].items()))
    return True, (f"Lean run theorem checked: {where}, in the logged command (evidence.py run) whose .olean (artifact "
                  f"manifest: {rec['parts']}; sha256 {rec['olean'][:16]}) and {rec['imports']} imports of the closure "
                  f"({labels}), each with its artifact manifest, are those files now, "
                  f"each the resolution of its module over the {len(rec['search'])} entries of the logged search path "
                  f"now and together the transitive import closure of the .olean's header imports, "
                  f"#print axioms [{', '.join(axioms)}]")


def olean_of(certify, module):
    """The .olean of a module of the bind pairs: BridgeCertifyEntries in <certify>/compose/lit, a
    bridge module BridgeCertify.<tag> in <certify>/lean (Lean's modToFilePath of its components,
    olean.py; an unsupported name is Inconsistent)."""
    if module == "BridgeCertifyEntries":
        return os.path.join(certify, "compose", "lit", "BridgeCertifyEntries.olean")
    try:
        return module_path(os.path.join(certify, "lean"), module)
    except OleanError as e:
        raise Inconsistent(str(e))


def bound(certify, s, cache):
    """The binding of the row's Lean run theorem to its Rocq premise (evidence.py bind): (ok, text),
    or Inconsistent."""
    log = os.path.join(certify, "compose", "log", "bind-certify.log")
    pairs_file = os.path.join(certify, "rocq", "bind.txt")
    step = os.path.join(cache["bridge"], "out", "step.ndjson")
    thm, stmt = f"BridgeCertifyEntry.{s}_runs", f"BridgeCertifyEntry.{s}_Runs"
    if "bind" not in cache:
        if not os.path.exists(pairs_file):
            cache["bind"] = ([f"no {pairs_file} (generate.py writes it)"], None)
        else:
            try:
                pairs = evidence.read_pairs(pairs_file)
            except ValueError as e:
                raise Inconsistent(str(e))
            problems, rec = evidence.verify_bind(log, step, {m: olean_of(certify, m) for _, _, m in pairs}, cache["roots"],
                                                 cache["evidence"][1])
            if rec is not None and rec["pairs"] != {a: (b, m) for a, b, m in pairs}:
                problems.append(f"{log}: its pairs are not those of {pairs_file}")
            cache["bind"] = (problems, rec)
    problems, rec = cache["bind"]
    if problems:
        return False, (f"Rocq run premise not bound: stale bind evidence: {'; '.join(problems[:2])}"
                       + (f" (and {len(problems) - 2} more)" if len(problems) > 2 else ""))
    if rec["pairs"].get(thm) != (stmt, "BridgeCertifyEntries"):
        return False, f"Rocq run premise not bound: {log} binds no {thm} to {stmt}"
    k, digest = rec["closures"][stmt]
    sha, lines = rec["exports"][thm]
    return True, (f"bound in the logged command (evidence.py bind, {log}; bind_statement.py --list): the type of {thm} is "
                  f"{stmt}, whose closure ({k} constants, digest {digest}) is identical in the proof export of {thm} alone "
                  f"(sha256 {sha[:16]}, {lines} lines) and in {step} (sha256 {rec['step'][:16]}), which Bridge.ImportStep "
                  f"imports as BridgeCertifyEntry_{s}_Runs.  The exporter loaded BridgeCertifyEntries from the file "
                  f"BridgeCertifyEntries.olean (artifact manifest sha256 {rec['oleans']['BridgeCertifyEntries'][:16]}) that the Lean run "
                  f"wrote, and each of the {rec['loaded'].get('BridgeCertifyEntries', 1) - 1} modules of its transitive "
                  f"import closure from the file that the Lean run loaded and hashed: recomputed now over the exporter's "
                  f"recorded search path (Lean's resolution rule, the .olean header imports), the same path and the "
                  f"same artifact manifest sha256 as the Lean run's evidence")


def recheck(where, root, file, name, vo, lists, logs=None):
    """The verdict of the raw Print Assumptions log of <root>.<file>.<name> (its PA_ .v in `where`, its logs in `logs`,
    default `where`; compose/run.sh writes them to log/), recomputed now against the current allow-list `lists`: (ok, text)."""
    key = f"{file}_{name}"
    pav, log, loc = os.path.join(where, f"PA_{key}.v"), *(os.path.join(logs or where, f) for f in (f"PA_{key}.log", f"LOC_{key}.log"))
    q = f"{root}.{file}.{name}"
    want = f"Require {root}.{file}.\nCheck {q}.\nPrint Assumptions {q}.\n"
    if mtime(log) is None:
        return False, f"no raw Print Assumptions log {log}"
    if mtime(pav) is None or read(pav) != want:
        return False, f"{pav} is missing or not the Check and Print Assumptions of {q}"
    if mtime(log) < mtime(pav) or mtime(log) < mtime(vo):
        return False, f"{log} is older than {pav} or {vo}"
    if not re.search(r"^([A-Za-z0-9_]+\.)*" + re.escape(name) + r"( :.*)?$", read(log), re.M):
        return False, f"{log} has no Check output of {name}"
    args = [log, "fail"]
    if mtime(loc) is not None:
        if mtime(loc) < mtime(log):
            return False, f"{loc} is older than {log}"
        args.append(loc)
    with tempfile.TemporaryDirectory() as d:
        allow = os.path.join(d, "allow-list.txt")
        with open(allow, "w", encoding="utf-8") as fh:
            fh.write("".join(read(f) + "\n" for f in lists))
        p = subprocess.run([sys.executable, CHECK_ASSUMPTIONS, allow] + args, capture_output=True, text=True)
    out = p.stdout.splitlines()
    m = re.search(r": (\d+) assumptions, (\d+) not in \S+ \((\d+) import flags under a module alias", out[0]) if out else None
    if p.returncode != 0 or not m or m.group(2) != "0":
        extra = [x.strip() for x in out[1:] if x.startswith("  ") and not x.startswith("  alias ")]
        why = (f"{m.group(2)} of its {m.group(1)} assumptions outside the current allow-list: "
               f"{', '.join(extra[:5])}{', ...' if len(extra) > 5 else ''}" if m and m.group(2) != "0" else
               squash(" ".join(out) + " " + p.stderr)[:300] or f"check_assumptions.py exits {p.returncode}")
        return False, f"{log} rechecked: {why}"
    return True, (f"{m.group(1)} assumptions recomputed from {log}, 0 outside the current allow-list"
                  f" ({m.group(3)} import flags under a module alias)")


def conditional(c4, rowid, tag, x, inputs, lists):
    """The row's conditional theorem Compiled<rowid>.<tag>_entry_compiled: (ok, text)."""
    v = os.path.join(c4, f"Compiled{rowid}.v")
    name = f"Compiled{rowid}.{tag}_entry_compiled"
    if not os.path.exists(v):
        return False, f"{name} not checked: no {v}"
    text = squash(read(v))
    args = (f"Entry{rowid}.entry Compare{x}.E_all Compare{x}.E_rn Compare{x}.E Compare{x}.rn_pairs Compare{x}.rn_pairs tp R "
            + " ".join(f"Entry{rowid}.{tag}_{p}" for p in PREMISES))
    if f"Theorem {tag}_entry_compiled tp :" not in text or f"FrontendEntry.entry_compiled {args}" not in text:
        return False, f"{name} not checked: {v} does not apply FrontendEntry.entry_compiled at the five lemmas"
    name += " (FrontendEntry.entry_compiled at the five Rocq checks)"
    problems, n = inputs.check(v, f"Frontend.Compiled{rowid}")
    if problems:
        return False, f"{name} not checked: {more(problems)}"
    ok, why = recheck(c4, "Frontend", f"Compiled{rowid}", f"{tag}_entry_compiled", v + "o", lists)
    if not ok:
        return False, f"{name} not checked: {why}"
    return True, f"{name} checked: its .vo not older than its {n} inputs; {why}"


def equation(c4, rowid, tag, x, inputs, lists):
    """The compilation equation of the row: (the name of its proof or None, text)."""
    v = os.path.join(c4, f"Compiles{rowid}.v")
    name = f"Compiles{rowid}.{tag}_compiles"
    if not os.path.exists(v):
        return None, (f"open (no Qed theorem proves Compiler.transf_clight_program Compare{x}.E = OK tp "
                      f"for the row's artifact: no {v})")
    text = read(v)
    if re.search(NOT_PROVED, uncommented(text)):
        raise Inconsistent(f"{v} has an Admitted, admit or axiom")
    lemmas = lemmas_of(text)
    if f"{tag}_compiles" not in lemmas:
        raise Inconsistent(f"{v} has no theorem {tag}_compiles")
    line, stmt, closed, _ = lemmas[f"{tag}_compiles"]
    m = re.fullmatch(r"Compiler\.transf_clight_program Compare" + re.escape(x) + r"\.E = (?:Errors\.)?OK (.+)", stmt)
    if not m:
        raise Inconsistent(f"{v}:{line}: {tag}_compiles states `{stmt}`, not the compilation equation of Compare{x}.E")
    if closed != "Qed":
        raise Inconsistent(f"{v}:{line}: {tag}_compiles is not closed by Qed")
    problems, n = inputs.check(v, f"Frontend.Compiles{rowid}")
    if problems:
        return None, f"open ({name} not checked: {more(problems)})"
    ok, why = recheck(c4, "Frontend", f"Compiles{rowid}", f"{tag}_compiles", v + "o", lists)
    if not ok:
        return None, f"open ({name} not checked: {why})"
    return name, f"discharged by {name} ({v}:{line}, Qed, = OK {m.group(1)}; its .vo not older than its {n} inputs; {why})"


def row_ids(row):
    """(S, X, rowid, tag) of a row with a Lean Entry constant (c5.sh's names)."""
    s = row["const"].split(".")[-1]
    x = s + "Wrap"
    fid = fid_of(row["function"])
    return s, x, f"{x}_{fid}", x[0].lower() + x[1:] + "_" + fid


def release_text(row):
    """The release application of the row: Release<rowid>.v."""
    s, x, rowid, tag = row_ids(row)
    c, e = f"Compare{x}", f"Entry{rowid}"
    entry = row["const"].replace(".", "_")
    word = f"Terminates Events.E0 (Integers.Int.repr {rocq_int(row['value'])})"
    checks = "".join(f"\n    {e}.{tag}_{p}" for p in PREMISES)
    return f"""(* Generated by audit/bridge/certify/release.py --generate: the release application of the
   row ({row['module']} {row['function']}, {row['word']}) of the certify table, FrontendEntry.entry_compiled
   applied at exactly the facts that the release record names for the row:
     runs      Box Runs of the entry, a hypothesis: the statement {entry}_Runs that Rocq
               imports from Lean's {row['const']}_Runs (:= {row['const']}.Runs), bound by
               evidence.py bind to the Lean theorem {row['const']}_runs (its proof is not
               imported);
     the five Rocq checks of {e}.v, each closed by Qed:
               {', '.join(f'{tag}_{p}' for p in PREMISES)};
     compiles  the compilation equation of {c}.E, a hypothesis. *)
From compcert Require Import Coqlib Errors Smallstep Behaviors.
From compcert Require Clight Asm Events Integers Compiler.
Require Bridge.ImportStep Bridge.EvalExpr.
From Frontend Require FrontendEntry {c} {e}.

Theorem {tag}_release (tp : Asm.program)
  (runs : Bridge.EvalExpr.Box Bridge.ImportStep.{entry}_Runs)
  (compiles : Compiler.transf_clight_program {c}.E = OK tp) :
  program_behaves (Asm.semantics tp) ({word}) /\\
  (forall beh, program_behaves (Asm.semantics tp) beh -> beh = {word}).
Proof.
  rewrite <- {e}.{tag}_word.
  exact (FrontendEntry.entry_compiled {e}.entry {c}.E_all {c}.E_rn {c}.E
    {c}.rn_pairs {c}.rn_pairs tp runs{checks}
    compiles).
Qed.
"""


def application(where, row, inputs, lists, adm=False):
    """The row's release application Release.Release<rowid>.<tag>_release in `where`: (ok, text)."""
    s, x, rowid, tag = row_ids(row)
    file = f"Release{rowid}"
    v, out = os.path.join(where, file + ".v"), os.path.join(where, file + ".out")
    name = f"Release.{file}.{tag}_release"
    if not os.path.exists(v):
        return False, f"{name} fails: no {v} (run.sh release generates and compiles it)"
    if read(v) != (release_text_adm if adm else release_text)(row):
        return False, f"{name} fails: {v} is not the text that release.py generates for the row"
    name += (f" ({f'FrontendEntry.entry_compiled_at at Entry{rowid}.adm and' if adm else 'FrontendEntry.entry_compiled at'} "
             f"{', '.join(f'{tag}_{p}' for p in PREMISES)} of Entry{rowid}.v; hypotheses runs (Box Bridge.ImportStep."
             f"BridgeCertifyEntry_{s}_Runs, bound to BridgeCertifyEntry.{s}_runs){', ' + ', '.join(ADM_PREMISES) if adm else ''} and compiles only)")
    if mtime(v + "o") is None or mtime(v + "o") < mtime(v):
        if mtime(out) is None or mtime(out) < mtime(v):
            return False, f"{name} fails: {file}.v not compiled ({out} missing or older than {v})"
        otext = read(out)
        err = first_error_line(otext, file + ".v")
        return False, (f"{name} fails: {file}.v does not compile ("
                       + (f"{file}.v:{err}: " if err else "no line: ") + f"{first_error_text(otext)})")
    problems, n = inputs.check(v, f"Release.{file}")
    if problems:
        return False, f"{name} fails: {more(problems)}"
    ok, why = recheck(where, "Release", file, f"{tag}_release", v + "o", lists)
    if not ok:
        return False, f"{name} fails: {why}"
    return True, f"{name} checked: its .vo not older than its {n} inputs; {why}"


def row_record(i, row, c4, certify, cache, inputs, lists, where=None):
    """(the row's line, its status: ok, fail or unreached, the counts it is in, whether its five
    Rocq checks are kernel-checked); `where` the directory of --apply or None."""
    const, function = row["const"], row["function"]
    s = const.split(".")[-1]
    if "refused" in row:
        # a malformed row, refused alone: nothing of it is read
        return (f"release row {i} - ({row['module']} {function}, {row['word']}): refused: malformed row "
                f"({row['refused']}); runs: not reached; Rocq checks: not reached; conditional theorem: not reached; "
                f"compilation equation: open; application: not generated (a malformed row); assembly theorem: not reached",
                "refused", set(), False)
    head = f"release row {i} {s if const != '-' else '-'} ({row['module']} {function}, {row['word']})"
    no_app = ("not run (no --apply: run.sh release generates and compiles it)" if where is None else
              "not generated (the five Rocq checks are not kernel-checked)")
    if const == "-":
        return (head + ": not reached: the table names no Lean Entry constant; runs: not reached; Rocq run premise not bound "
                "(no Lean Entry constant); "
                "Rocq checks: not reached; conditional theorem: not reached; compilation equation: open; "
                f"application: {no_app}; assembly theorem: not reached", "unreached", set(), False)
    s, x, rowid, tag = row_ids(row)
    runs_ok, runs = lean_runs(certify, s, function, cache)
    bound_ok, bind = (bound(certify, s, cache) if runs_ok else
                      (False, "Rocq run premise not bound (the Lean run theorem is not checked)"))
    runs_col = (f"Lean proof checked and bound to the Rocq premise; the premise itself remains a hypothesis of the Rocq "
                f"theorem ({runs}; {bind})" if bound_ok else f"{runs}; {bind}")
    runs_proof = None  # Box Runs: Lean's proof is checked and bound to it, not imported (a Box file compiles at no row yet)
    vname = f"Entry{rowid}.v"
    v = os.path.join(c4, vname)

    def line(status, checks, cond, eq, cond_ok, eq_proof, app=no_app):
        if not cond_ok:
            asm = "not checked (the conditional theorem is not checked)"
        else:
            proofs = [("Box Runs", runs_proof), ("the compilation equation", eq_proof)]
            unproved = [p for p, n in proofs if n is None] + ([f"{ADM_HYPS} ({adm_sat[1]})"] if adm else [])
            asm = ("every premise discharged (" + ", ".join(f"{p} by {n}" for p, n in proofs) + ")" if not unproved else
                   "conditional: open premises: " + ", ".join(unproved))
        return (f"{head}: {status}; runs: {runs_col}; Rocq checks: {checks}; conditional theorem: {cond}; "
                f"compilation equation: {eq}; application: {app}; assembly theorem: {asm}")

    counts = ({"runs"} if runs_ok else set()) | ({"bound"} if bound_ok else set())
    if not os.path.exists(v):
        return (line(f"not reached: no {v} (c5.sh reaches a certify row when C0 exported {x})", "not reached", "not reached",
                     "open", False, None), "unreached", counts, False)
    eq_proof, eq = equation(c4, rowid, tag, x, inputs, lists)
    if eq_proof:
        counts.add("equation")
    if mtime(v) < cache["table"]:
        why = f"stale: {v} is older than the table"
        return line(f"no premise checked ({why})", "not checked", "not checked", eq, False, eq_proof), "fail", counts, False
    text = read(v)
    want = f"Abbreviation entry := Bridge.ImportStep.{const.replace('.', '_')}."
    if want not in text:
        raise Inconsistent(f"{v}: no `{want}`")
    if re.search(NOT_PROVED, uncommented(text)):
        raise Inconsistent(f"{v} has an Admitted, admit or axiom")
    lemmas, adm = lemmas_of(text), adm_form(text, x, v)
    cites = []
    for p in PREMISES + ["word"]:
        name = f"{tag}_{p}"
        if name not in lemmas:
            raise Inconsistent(f"{v} has no lemma {name}")
        n, stmt, closed, _ = lemmas[name]
        exp = (f"FrontendEntry.entry_word entry = Integers.Int.repr {rocq_int(row['value'])}" if p == "word"
               else (expected_statement_adm if adm else expected_statement)(p, x))
        if stmt != exp:
            raise Inconsistent(f"{v}:{n}: {name} states `{stmt}`, not `{exp}`")
        if closed != "Qed":
            raise Inconsistent(f"{v}:{n}: {name} is not closed by Qed")
        if p != "word":
            cites.append((p, n))
    vo, out = v + "o", os.path.join(c4, f"Entry{rowid}.out")
    lemma_lines = ", ".join(f"{p} :{n}" for p, n in cites)
    if mtime(vo) is not None and mtime(vo) >= mtime(v):
        problems, n = inputs.check(v, f"Frontend.Entry{rowid}")
        if problems:
            why = f"stale inputs: {more(problems)}"
            return line(f"no premise checked ({why})", f"not checked ({why})", "not checked", eq, False, eq_proof), "fail", counts, False
        counts.add("checks")
        form = f" in the admitted-call form at Entry{rowid}.adm" if adm else ""
        checks = f"entry_check, chain, tags, rn, noext kernel-checked{form} ({v}: {lemma_lines}; {vo} not older than its {n} inputs)"
        cond_ok, cond = (conditional_adm(c4, row, inputs, lists) if adm else
                         conditional(c4, rowid, tag, x, inputs, lists))
        if cond_ok:
            counts.add("conditional")
        if adm:  # ADM: adm_sat is read by line(), the assembly column
            counts.add("adm")
            if where is None:
                adm_sat = (False, "satisfiability not checked: no --apply")
            else:
                if "witness" not in cache:
                    cache["witness"] = adm_witness(cache.get("wdir"), cache.get("wlists"), cache.get("frontend"))
                adm_sat = satisfiability(where, row, inputs, lists, cache["witness"], cache.get("wdir"), cache["bridge"])
            if adm_sat[0]:
                counts.add("adm satisfiable")
        if cond_ok and runs_proof and eq_proof and not adm:
            counts.add("every")
        app_ok, app = (None, no_app) if where is None else application(where, row, inputs, lists, adm)
        if app_ok is not None:
            counts.add("application" if app_ok else "application fails")
        ok = cond_ok and runs_ok and bound_ok and app_ok is not False
        status = ("conditional theorem checked" if ok else
                  "release application fails" if cond_ok and runs_ok and bound_ok else
                  "Rocq run premise not bound" if cond_ok and runs_ok else
                  "Lean run theorem not checked" if cond_ok else "conditional theorem not checked")
        return line(status, checks, cond, eq, cond_ok, eq_proof, app), "ok" if ok else "fail", counts, True
    if mtime(out) is None or mtime(out) < mtime(v):
        what = f"no premise checked ({vname} not compiled: {out} missing or older than {v})"
        return line(what, "not checked", "not checked", eq, False, eq_proof), "fail", counts, False
    otext = read(out)
    err = first_error_line(otext, vname)
    if err is None:
        what = f"no premise checked ({vname} does not compile, no line: {first_error_text(otext)})"
        return line(what, "not checked", "not checked", eq, False, eq_proof), "fail", counts, False
    at = [nm for nm, (first, _, _, last) in lemmas.items() if first <= err <= last]
    lemma = at[0] if at else None
    premise = lemma[len(tag) + 1:] if lemma and lemma.startswith(tag + "_") else None
    after = [p for p, n in cites if n > err]
    if premise in PREMISES:
        what = f"first failing premise: {premise} ({vname}:{err}, in {lemma}: {first_error_text(otext)})"
    else:
        where = (f"in {lemma}, not a premise" if lemma else
                 "before the premises" if err < cites[0][1] else "outside the lemmas")
        what = f"no premise fails, no .vo: {vname}:{err} fails {where} ({first_error_text(otext)})"
    before = [p for p, n in cites if n < err and p != premise]
    what += (f"; closed before it (in that run, no .vo): {', '.join(before) or 'none'}; "
             f"not checked: {', '.join(p for p in after) or 'none'}")
    return line(what, "not kernel-checked (no .vo)", "not checked", eq, False, eq_proof), "fail", counts, False


def main(argv):
    usage = ("usage: release.py [--entries <table>] [--c4 <dir>] [--certify <dir>] [--bridge <dir>] [--lake <dir>] "
             "[--trusted <list>]... [--generate <dir> | --apply <dir>] [--out <file>] [--witness <dir>] "
             "[--witness-trusted <list>]")
    opts = {"--entries": "audit/bridge/certify/entries.txt", "--c4": "build/frontend/c4",
            "--certify": "build/bridge/certify", "--bridge": None, "--lake": None, "--generate": None, "--apply": None,
            "--out": None, "--witness": None, "--witness-trusted": None}
    lists = []
    args = list(argv)
    while args:
        k = args.pop(0)
        if (k not in opts and k != "--trusted") or not args:
            print(usage)
            return 2
        if k == "--trusted":
            lists.append(args.pop(0))
        else:
            opts[k] = args.pop(0)
    if opts["--generate"] and opts["--apply"]:
        print(usage)
        return 2
    if not lists:
        lists = [os.environ.get("TRUSTED_ASSUMPTIONS") or os.path.join(ROOT, "audit", "bridge", "compose", "trusted-assumptions.txt"),
                 os.path.join(ROOT, "audit", "bridge", "frontend", "compiler-statement.txt")]
    bridge = opts["--bridge"] or os.path.join(opts["--certify"], "compose")
    wlists = [opts["--witness-trusted"] or os.environ.get("TRUSTED_ASSUMPTIONS")
              or os.path.join(ROOT, "audit", "bridge", "compose", "trusted-assumptions.txt")]
    cache = {"table": mtime(opts["--entries"]) or 0, "lake": opts["--lake"], "bridge": bridge,
             "wdir": opts["--witness"], "wlists": wlists, "frontend": opts["--c4"]}
    where = opts["--apply"]
    # HelperExports.<P>: the row compose's helper exports (generate.py --frontend, ADM), loaded by the
    # Sat files through Bridge.FrontendTable
    inputs = Inputs(opts["--c4"], bridge, where, extra=[("HelperExports", helper_exports(bridge))])
    try:
        missing = [f for f in lists + (wlists if opts["--witness"] else []) if not os.path.isfile(f)]
        if missing:
            raise Inconsistent(f"no allow-list file {', '.join(missing)}")
        rows = read_table(opts["--entries"])
        if not rows:
            raise Inconsistent(f"{opts['--entries']} has no row")
        recs = [row_record(i, r, opts["--c4"], opts["--certify"], cache, inputs, lists, where) for i, r in enumerate(rows, 1)]
    except (Inconsistent, OSError) as e:
        print(f"# release: INCONSISTENT: {e}")
        return 2
    n = len(rows)
    if opts["--generate"]:
        return generate(opts, rows, recs)

    def having(what):
        got = [i for i, (_, _, c, _) in enumerate(recs, 1) if what in c]
        return f"{len(got)} of {n}" + (": " + " ".join(f"#{i}" for i in got) if got else "")

    def status(st):
        got = [f"#{i}" for i, (_, s, _, _) in enumerate(recs, 1) if s == st]
        return " ".join(got) or "none"

    ok = [i for i, (_, st, _, _) in enumerate(recs, 1) if st == "ok"]
    app_fails = [f"#{i}" for i, (_, _, c, _) in enumerate(recs, 1) if "application fails" in c]
    app = (f"{having('application')} (FrontendEntry.entry_compiled at the five named Rocq checks, hypotheses Box Runs and "
           f"the compilation equation only, its raw Print Assumptions log rechecked against the current allow-list); "
           f"release application fails: {' '.join(app_fails) or 'none'}" if where else
           "not run (no --apply)")
    lines = [r for r, _, _, _ in recs]
    lines.append(f"# release ({opts['--entries']}, {opts['--c4']}, {opts['--certify']}, allow-list {' + '.join(lists)}): "
                 f"{n} certify rows; assembly theorem with every premise discharged: {having('every')} (Box Runs: "
                 f"a hypothesis of the Rocq theorem at every row); conditional theorem <tag>_entry_compiled checked: {having('conditional')} (FrontendEntry.entry_compiled "
                 f"at the five Rocq checks, its raw Print Assumptions log rechecked against the current allow-list; its premises Box "
                 f"Runs and the compilation equation stay hypotheses); release application <tag>_release checked: {app}; "
                 f"Lean run theorem checked: {having('runs')}; Lean proof bound to the Rocq premise (the premise itself a "
                 f"hypothesis of the Rocq theorem): {having('bound')}; "
                 f"five Rocq checks kernel-checked: {having('checks')}; compilation equation discharged: {having('equation')}; "
                 f"rows with the conditional theorem, the Lean run theorem bound to its premise{',' if where else ' and'} "
                 f"the five checks"
                 f"{' and the release application' if where else ''}: {len(ok)} of {n}; "
                 f"without them: {status('fail')}; not reached: {status('unreached')}"
                 + (f"; refused (malformed rows, each alone): {status('refused')}" if status('refused') != "none" else "")
                 + (f"; admitted-call form (FrontendEntry.entry_compiled_at at Entry<rowid>.adm; its premises "
                    f"{ADM_HYPS} on the list rows stay hypotheses as well): {having('adm')}; their satisfiability"
                    f" (Sat<rowid>.<tag>_adm_sat: the compiled FrontendTable.big_nat_satisfiable of --witness, the "
                    f"row compose, applied at Entry<rowid>.adm in one kernel-checked theorem): "
                    f"{having('adm satisfiable') if where else 'not checked (no --apply)'}"
                    + (f" (the witness: {cache['witness'][1]})" if "witness" in cache else "")
                    if having('adm')[0] != "0" else ""))
    text = "\n".join(lines) + "\n"
    sys.stdout.write(text)
    if opts["--out"]:
        with open(opts["--out"], "w", encoding="utf-8") as fh:
            fh.write(text)
    return 3 if app_fails else 0 if len(ok) == n else 1


def generate(opts, rows, recs):
    """--generate: the release application of every row whose five Rocq checks are kernel-checked."""
    where = opts["--generate"]
    os.makedirs(where, exist_ok=True)
    done, lines, names = [], [], []
    for i, (row, (_, _, _, checked)) in enumerate(zip(rows, recs), 1):
        if not checked:
            continue
        _, _, rowid, tag = row_ids(row)
        adm = "adm" in recs[i - 1][2]
        v = os.path.join(where, f"Release{rowid}.v")
        with open(v, "w", encoding="utf-8") as fh:
            fh.write((release_text_adm if adm else release_text)(row))
        done.append(i)
        names.append(f"Release{rowid} {tag}_release\n")
        lines.append(f"release generate row {i}: {v} (Release.Release{rowid}.{tag}_release"
                     + (", the admitted-call form" if adm else "") + ")")
        if adm:
            sat = os.path.join(where, f"Sat{rowid}.v")
            with open(sat, "w", encoding="utf-8") as fh:
                fh.write(sat_text(row))
            names.append(f"Sat{rowid} {tag}_adm_sat\n")
            lines.append(f"release generate row {i}: {sat} (Release.Sat{rowid}.{tag}_adm_sat, its satisfiability: "
                         f"FrontendTable.big_nat_satisfiable at Entry{rowid}.adm)")
    with open(os.path.join(where, "rows.txt"), "w", encoding="utf-8") as fh:
        fh.write("".join(names))
    refused = [f"#{i}" for i, row in enumerate(rows, 1) if "refused" in row]
    rest = [f"#{i}" for i in range(1, len(rows) + 1) if i not in done and f"#{i}" not in refused]
    lines.append(f"# release generate ({where}): {len(done)} of {len(rows)} rows generated"
                 + (": " + " ".join(f"#{i}" for i in done) if done else "")
                 + f"; not generated (the five Rocq checks not kernel-checked): {' '.join(rest) or 'none'}"
                 + (f"; refused (malformed rows): {' '.join(refused)}" if refused else ""))
    text = "\n".join(lines) + "\n"
    sys.stdout.write(text)
    if opts["--out"]:
        with open(opts["--out"], "w", encoding="utf-8") as fh:
            fh.write(text)
    return 0


# ADM: the admitted-call form of a row.  c5.sh C5_ADM=1 generates a row
# whose E_rn reaches an external function or a builtin from its main (its Noext probe: noext_b false) at its
# table of admitted externals: Entry<X>_<fid>.v defines ADM_DEF (adm, TransportCheck.reach_ext E_rn by
# vm_compute), its lemmas entry_check, chain and noext state FrontendEntry.entry_check_adm_b adm,
# FrontendEntry.entry_chain_adm_b adm and Inject.side_b && TransportCheck.adm_ext_b adm
# (expected_statement_adm; tags and rn as in the plain form), and Compiled<X>_<fid>.v applies
# FrontendEntry.entry_compiled_at at adm and every list rows of external functions with their semantics, with
# three more premises over CompCert's external_functions_sem (conditional_adm reads them as c5.sh states them):
#   rows_ok     forall p q, Forall (Frontend.Transport.row_ok p q) rows
#   adm_rows    incl Entry<X>_<fid>.adm (map fst rows)
#   adm_rename  Frontend.Globals.ext_rename_at (sw_app (sw_build rn_pairs nil)) (fun ef => In ef Entry<X>_<fid>.adm)
# The record of such a row has the same columns, at those statements; its release application
# Release<X>_<fid>.v (release_text_adm) is entry_compiled_at applied at exactly the five lemmas, with Box Runs,
# the three premises above and the compilation equation as its only hypotheses, and its assembly theorem lists
# the three among its open premises (a row of this form is never "every premise discharged").
# Their satisfiability (the NON-VACUITY rule: a concrete semantics meets the three): --generate also writes
# Sat<X>_<fid>.v (sat_text, one line `Sat<X>_<fid> <tag>_adm_sat` of rows.txt, compiled and its Print
# Assumptions checked by run.sh release as the application is).  Its <tag>_adm_big (vm_compute, then
# reflexivity) proves Entry<X>_<fid>.adm equal to BIG_A, the literal that compose/FrontendTable.v's
# sig_big_nat, big_nat_ef and big_A unfold to; its <tag>_adm_sat (the join as one
# kernel check) is FrontendTable.big_nat_satisfiable (Qed) rewritten by <tag>_adm_big, at
# Entry<X>_<fid>.adm itself: at every list inits, one semantics ES with CompCert's extcall_properties at
# every name and signature, Entry<X>_<fid>.adm <> nil, Satisfiable.row_at at every pair of programs at
# FrontendTable.big_rows (lean_big_usize_to_nat at alloc_init_sem big_nat_spec), the inclusion of
# Entry<X>_<fid>.adm in the externals of big_rows and Satisfiable.rename_at at Entry<X>_<fid>.adm at every
# renaming: the three premises, each stated over that semantics (Satisfiable.row_at_use and
# rename_at_use: at external_functions_sem they are Transport.row_ok and Globals.ext_rename_at).  The Sat
# file loads Frontend.Entry<X>_<fid> and Bridge.FrontendTable in one Rocq file, so both are compiled at one
# Bridge.ImportStep: FrontendTable.v compiles in the row compose itself (generate.py --frontend writes
# frontend.sh, run after c4.sh and c5.sh --table: FrontendTable.v and its Require closure in the row compose
# directory, Frontend.<P> from build/frontend/c4, HelperExports.<P> in its sibling helper-exports, and
# compose/run.sh's pa_check of big_nat_satisfiable in fail mode).  adm_witness reads that theorem from compiled evidence only, the compose work directory --witness
# (run.sh release: RELEASE_WITNESS, default the row compose <certify>/compose; Bridge.<P> in it, Frontend.<P>
# in --c4, HelperExports.<P> in its sibling helper-exports), its allow-list --witness-trusted (default
# TRUSTED_ASSUMPTIONS or compose/trusted-assumptions.txt, the list of frontend.sh's own check; the summary
# line names the witness's verdict): its FrontendTable.v is the reviewed audit/bridge/compose/FrontendTable.v
# by sha256 (so the compiled statement is the reviewed one), its .vo has fresh inputs (Inputs, at those
# roots), and its raw Print Assumptions log (pa_check: PA_FrontendTable_big_nat_satisfiable.v in the
# directory, its logs in log/) is rechecked now against --witness-trusted; a missing artifact, a stale one or
# an assumption outside the list is no witness.  The text of the reviewed source (the three definitions and
# the statement of big_nat_satisfiable, Qed: adm_witness_text) is checked as well and is labelled
# "textual"; alone it is no witness.  satisfiability then binds the row by <tag>_adm_sat: --witness is
# --bridge (the Bridge.FrontendTable that the Sat file loaded is the witness's .vo), the Sat file is
# sat_text, its .vo has fresh inputs with Bridge.FrontendTable among them, and its raw Print Assumptions log
# of <tag>_adm_sat (big_nat_satisfiable's assumptions with the row's) is rechecked against the release
# list.  A row whose adm is another table (its Sat file does not compile) has no witness: the column says
# so, and the premises stay open without a satisfiability proof.
ADM_DEF = "Definition adm : list AST.external_function := Eval vm_compute in TransportCheck.reach_ext Compare{x}.E_rn."
ADM_PREMISES = ["rows_ok", "adm_rows", "adm_rename"]
ADM_HYPS = "rows_ok, adm_rows and adm_rename"
BIG_A = ('AST.EF_external "lean_big_usize_to_nat"%string (AST.mksignature (AST.Xlong :: nil) AST.Xptr AST.cc_default)'
         ' :: nil')
FRONTEND_TABLE = os.path.join(ROOT, "audit", "bridge", "compose", "FrontendTable.v")
BIG_DEFS = ["Definition sig_big_nat : signature := mksignature (Xlong :: nil) Xptr cc_default.",
            'Definition big_nat_ef : external_function := EF_external "lean_big_usize_to_nat"%string sig_big_nat.',
            "Definition big_A : list external_function := big_nat_ef :: nil."]
BIG_SAT = ("forall inits : list string, exists ES : string -> signature -> extcall_sem, "
           "(forall name sg, extcall_properties (ES name sg) sg) /\\ big_A <> nil /\\ "
           "(forall p q, Forall (Bridge.Satisfiable.row_at ES p q) big_rows) /\\ incl big_A (map fst big_rows) /\\ "
           "(forall g, Bridge.Satisfiable.rename_at ES g (fun ef => In ef big_A))")


def adm_form(text, x, v):
    """Whether the Entry file `v` (its text) is c5.sh's admitted-call form (ADM_DEF); another
    definition of adm is an inconsistency."""
    plain = uncommented(text)
    if ADM_DEF.format(x=x) in squash(plain):
        return True
    if re.search(r"^\s*Definition\s+adm\b", plain, re.M):
        raise Inconsistent(f"{v} defines adm otherwise than `{ADM_DEF.format(x=x)}`")
    return False


def expected_statement_adm(premise, x):
    """The statement of the lemma <tag>_<premise> of an Entry file of the admitted-call form."""
    c = f"Compare{x}"
    return {
        "entry_check": "FrontendEntry.entry_check_adm_b adm entry = true",
        "chain": f"FrontendEntry.entry_chain_adm_b adm entry {c}.E_all = true",
        "noext": f"Inject.side_b {c}.E_rn {c}.E_rn && TransportCheck.adm_ext_b adm {c}.E_rn = true",
    }.get(premise) or expected_statement(premise, x)


def adm_statement(row, binder="tp"):
    """The squashed head of c5.sh's admitted-call theorem <tag>_entry_compiled, to its last premise."""
    _, x, rowid, tag = row_ids(row)
    c, e = f"Compare{x}", f"Entry{rowid}"
    return (f"Theorem {tag}_entry_compiled {binder} (rows : list (AST.external_function * Events.extcall_sem)) : "
            f"Bridge.EvalExpr.Box (Bridge.ImportStep.BridgeGeneralEntry_Entry_Runs Bridge.ImportStep."
            f"{row['const'].replace('.', '_')}) -> (forall p q, Forall (Frontend.Transport.row_ok p q) rows) -> "
            f"incl {e}.adm (map fst rows) -> Frontend.Globals.ext_rename_at (Frontend.Temps.sw_app "
            f"(Frontend.Temps.sw_build {c}.rn_pairs nil)) (fun ef => In ef {e}.adm) -> "
            f"Compiler.transf_clight_program {c}.E = OK tp ->")


def conditional_adm(c4, row, inputs, lists):
    """The conditional theorem Compiled<rowid>.<tag>_entry_compiled of a row of the admitted-call form: (ok, text)."""
    _, x, rowid, tag = row_ids(row)
    c, e = f"Compare{x}", f"Entry{rowid}"
    v = os.path.join(c4, f"Compiled{rowid}.v")
    name = f"Compiled{rowid}.{tag}_entry_compiled"
    if not os.path.exists(v):
        return False, f"{name} not checked: no {v}"
    text = squash(read(v))
    args = (f"{e}.entry {c}.E_all {c}.E_rn {c}.E {c}.rn_pairs {c}.rn_pairs tp {e}.adm rows R "
            + " ".join(f"{e}.{tag}_{p}" for p in PREMISES) + " ROWS INC EX P")
    if adm_statement(row) not in text or f"FrontendEntry.entry_compiled_at {args}" not in text:
        return False, (f"{name} not checked: {v} does not state c5.sh's admitted-call theorem or does not apply "
                       f"FrontendEntry.entry_compiled_at at {e}.adm and the five lemmas")
    name += (f" (FrontendEntry.entry_compiled_at at {e}.adm and the five Rocq checks; premises Box Runs, "
             f"{', '.join(ADM_PREMISES)} and the compilation equation)")
    problems, n = inputs.check(v, f"Frontend.Compiled{rowid}")
    if problems:
        return False, f"{name} not checked: {more(problems)}"
    ok, why = recheck(c4, "Frontend", f"Compiled{rowid}", f"{tag}_entry_compiled", v + "o", lists)
    if not ok:
        return False, f"{name} not checked: {why}"
    return True, f"{name} checked: its .vo not older than its {n} inputs; {why}"


def release_text_adm(row):
    """The release application of a row of the admitted-call form: Release<rowid>.v."""
    s, x, rowid, tag = row_ids(row)
    c, e = f"Compare{x}", f"Entry{rowid}"
    entry = row["const"].replace(".", "_")
    word = f"Terminates Events.E0 (Integers.Int.repr {rocq_int(row['value'])})"
    checks = "".join(f"\n    {e}.{tag}_{p}" for p in PREMISES)
    return f"""(* Generated by audit/bridge/certify/release.py --generate: the release application of the
   row ({row['module']} {row['function']}, {row['word']}) of the certify table in the admitted-call form
   (c5.sh C5_ADM=1), FrontendEntry.entry_compiled_at applied at the row's table
   {e}.adm of admitted externals and at exactly the facts that the release record names for the row:
     runs        Box Runs of the entry, a hypothesis: the statement {entry}_Runs that Rocq
                 imports from Lean's {row['const']}_Runs (:= {row['const']}.Runs), bound by
                 evidence.py bind to the Lean theorem {row['const']}_runs (its proof is not
                 imported);
     the five Rocq checks of {e}.v, each closed by Qed:
                 {', '.join(f'{tag}_{p}' for p in PREMISES)};
     rows_ok     the list rows meets Transport.row_ok at every pair of programs, a hypothesis;
     adm_rows    {e}.adm is included in the externals of rows, a hypothesis;
     adm_rename  Globals.ext_rename_at at the renaming of {c}.rn_pairs and the externals
                 of {e}.adm, a hypothesis;
     compiles    the compilation equation of {c}.E, a hypothesis.
   rows_ok, adm_rows and adm_rename are stated over CompCert's external_functions_sem; at a row
   whose Sat{rowid}.{tag}_adm_sat compiles (FrontendTable.big_nat_satisfiable at {e}.adm,
   one kernel-checked theorem), their three counterparts at one semantics ES with CompCert's
   extcall_properties (Satisfiable.row_at and rename_at at ES) hold (release.py, ADM). *)
From compcert Require Import Coqlib Errors Smallstep Behaviors.
From compcert Require AST Clight Asm Events Integers Compiler.
Require Bridge.ImportStep Bridge.EvalExpr.
From Frontend Require Temps Globals Transport FrontendEntry {c} {e}.

Theorem {tag}_release (tp : Asm.program) (rows : list (AST.external_function * Events.extcall_sem))
  (runs : Bridge.EvalExpr.Box Bridge.ImportStep.{entry}_Runs)
  (rows_ok : forall p q, Forall (Frontend.Transport.row_ok p q) rows)
  (adm_rows : incl {e}.adm (map fst rows))
  (adm_rename : Frontend.Globals.ext_rename_at (Frontend.Temps.sw_app (Frontend.Temps.sw_build {c}.rn_pairs nil))
     (fun ef => In ef {e}.adm))
  (compiles :
     Compiler.transf_clight_program {c}.E = OK tp) :
  program_behaves (Asm.semantics tp) ({word}) /\\
  (forall beh, program_behaves (Asm.semantics tp) beh -> beh = {word}).
Proof.
  rewrite <- {e}.{tag}_word.
  exact (FrontendEntry.entry_compiled_at {e}.entry {c}.E_all {c}.E_rn {c}.E
    {c}.rn_pairs {c}.rn_pairs tp {e}.adm rows runs{checks}
    rows_ok adm_rows adm_rename
    compiles).
Qed.
"""


def sat_text(row):
    """The satisfiability of the three premises of a row of the admitted-call form: Sat<rowid>.v (ADM),
    <tag>_adm_big (Entry<rowid>.adm = BIG_A) and <tag>_adm_sat (FrontendTable.big_nat_satisfiable at
    Entry<rowid>.adm, one kernel-checked theorem).  It imports List for its Open Scope list_scope: BIG_A's
    `::` has no interpretation without it (b3, at the tree 2162dd73c: `Unknown interpretation for
    notation "_ :: _"` at Sat<rowid>.v:13)."""
    _, x, rowid, tag = row_ids(row)
    e = f"Entry{rowid}"
    return f"""(* Generated by audit/bridge/certify/release.py --generate (the
   join as one kernel check): the row ({row['module']} {row['function']}, {row['word']}) of the
   certify table admits exactly lean_big_usize_to_nat: its table {e}.adm (TransportCheck.reach_ext
   of its E_rn) is the literal that compose/FrontendTable.v's sig_big_nat, big_nat_ef and big_A
   unfold to ({tag}_adm_big), and {tag}_adm_sat is FrontendTable.big_nat_satisfiable at {e}.adm:
   at every list inits, one semantics ES with CompCert's extcall_properties at every name and
   signature meets the three premises rows_ok, adm_rows and adm_rename of Release{rowid}.v, each
   stated over ES (Satisfiable.row_at and rename_at), at FrontendTable.big_rows.  This file loads
   Frontend.{e} and Bridge.FrontendTable, so both are compiled at the row compose's one
   Bridge.ImportStep (release.py, ADM).  It covers this one row's table. *)
From Stdlib Require Import String List.
From compcert Require AST Events.
From Frontend Require {e}.
Require Bridge.Satisfiable Bridge.FrontendTable.

Lemma {tag}_adm_big : {e}.adm =
  {BIG_A}.
Proof. vm_compute. reflexivity. Qed.

Theorem {tag}_adm_sat : forall inits : list string, exists ES : string -> AST.signature -> Events.extcall_sem,
  (forall name sg, Events.extcall_properties (ES name sg) sg) /\\ {e}.adm <> nil /\\
  (forall p q, Forall (Bridge.Satisfiable.row_at ES p q) Bridge.FrontendTable.big_rows) /\\
  incl {e}.adm (map fst Bridge.FrontendTable.big_rows) /\\
  (forall g, Bridge.Satisfiable.rename_at ES g (fun ef => In ef {e}.adm)).
Proof.
  rewrite {tag}_adm_big.
  exact Bridge.FrontendTable.big_nat_satisfiable.
Qed.
"""


def helper_exports(bridge):
    """The HelperExports directory of the compose work directory `bridge`: its sibling helper-exports."""
    return os.path.join(os.path.dirname(os.path.abspath(bridge)), "helper-exports")


def adm_witness_text(path=FRONTEND_TABLE):
    """The textual check: whether the text of compose/FrontendTable.v has BIG_DEFS and
    big_nat_satisfiable, Qed, at BIG_SAT: (ok, text).  Alone it is no witness (adm_witness)."""
    if not os.path.exists(path):
        return False, f"no {path}"
    text = read(path)
    lines = [ln.strip() for ln in uncommented(text).splitlines()]
    missing = [d for d in BIG_DEFS if d not in lines]
    if missing:
        return False, f"{path} does not define `{missing[0]}`"
    got = lemmas_of(text).get("big_nat_satisfiable")
    if not got or got[1] != BIG_SAT or got[2] != "Qed":
        return False, f"{path}: big_nat_satisfiable is not the theorem `{BIG_SAT}` closed by Qed"
    at = ", ".join(f":{1 + [ln.strip() for ln in text.splitlines()].index(d)}" for d in BIG_DEFS)
    return True, f"{os.path.relpath(path, ROOT)}{at} (sig_big_nat, big_nat_ef, big_A), big_nat_satisfiable :{got[0]}"


def sha256(path):
    with open(path, "rb") as fh:
        return hashlib.sha256(fh.read()).hexdigest()


WITNESS = "Bridge.FrontendTable.big_nat_satisfiable"


def adm_witness(wdir, lists, frontend, path=FRONTEND_TABLE):
    """The witness of the satisfiability of the three premises of the admitted-call form, from compiled
    evidence only (ADM): big_nat_satisfiable of FrontendTable.vo in the compose work directory
    `wdir` (--witness; Frontend.<P> in `frontend`, --c4, HelperExports.<P> in helper_exports(wdir)), the source
    bound to the reviewed `path` by sha256, the .vo with fresh inputs, the raw Print Assumptions log rechecked
    against `lists`: (ok, text).  The reason of a refusal starts with
    "missing witness artifact", "stale witness" or "witness refused"."""
    t_ok, t_text = adm_witness_text(path)
    if not t_ok:
        return False, f"witness refused: the reviewed source fails the textual check: {t_text}"
    textual = f"textual: {t_text}"
    if not wdir:
        return False, f"missing witness artifact: no --witness (the compose work directory of compose/run.sh); {textual} only"
    v = os.path.join(wdir, "FrontendTable.v")
    if not os.path.isdir(wdir):
        return False, f"missing witness artifact: no compose work directory {wdir}; {textual} only"
    if not os.path.isfile(v):
        return False, f"missing witness artifact: no {v}; {textual} only"
    h, want = sha256(v), sha256(path)
    if h != want:
        return False, (f"stale witness: {v} (sha256 {h[:16]}) is not the reviewed {os.path.relpath(path, ROOT)} "
                       f"(sha256 {want[:16]}); {textual} only")
    if mtime(v + "o") is None:
        return False, f"missing witness artifact: no {v}o; {textual} only"
    if not frontend:
        return False, f"missing witness artifact: no Frontend directory (--c4) for {v}o; {textual} only"
    inputs = Inputs(frontend, wdir, extra=[("HelperExports", helper_exports(wdir))])
    problems, n = inputs.check(v, "Bridge.FrontendTable")
    if problems:
        return False, f"stale witness: {WITNESS}: {more(problems)}; {textual} only"
    ok, why = recheck(wdir, "Bridge", "FrontendTable", "big_nat_satisfiable", v + "o", lists, os.path.join(wdir, "log"))
    if not ok:
        kind = ("missing witness artifact" if why.startswith("no raw") or " is missing or not " in why else
                "stale witness" if " is older than " in why else "witness refused")
        return False, f"{kind}: {WITNESS}: {why}; {textual} only"
    return True, (f"compiled: {WITNESS} of {v} (sha256 {h[:16]}, the reviewed source), its .vo not older than its {n} "
                  f"inputs; {why} (against {' + '.join(lists)}); {textual}")


def satisfiability(where, row, inputs, lists, witness, wdir, bridge):
    """The satisfiability of the three premises on rows of a row of the admitted-call form (ADM): the row's
    Release.Sat<rowid>.<tag>_adm_sat, FrontendTable.big_nat_satisfiable at Entry<rowid>.adm in one
    kernel-checked theorem, at the compiled witness `witness` (adm_witness of `wdir`, which must be the row
    compose `bridge`: the Bridge.FrontendTable that the Sat file loads): (ok, text)."""
    _, x, rowid, tag = row_ids(row)
    file = f"Sat{rowid}"
    v, out = os.path.join(where, file + ".v"), os.path.join(where, file + ".out")
    name = f"Release.{file}.{tag}_adm_sat"
    w_ok, w_text = witness
    if not w_ok:
        return False, f"no satisfiability witness: {w_text}"
    if os.path.realpath(wdir) != os.path.realpath(bridge):
        return False, (f"no satisfiability witness: --witness {wdir} is not the row compose {bridge} (--bridge), whose "
                       f"Bridge.FrontendTable {name} loads")
    if not os.path.exists(v):
        return False, f"no satisfiability witness: no {v} (run.sh release generates and compiles it)"
    if read(v) != sat_text(row):
        return False, f"no satisfiability witness: {v} is not the text that release.py generates for the row"
    if mtime(v + "o") is None or mtime(v + "o") < mtime(v):
        if mtime(out) is None or mtime(out) < mtime(v):
            return False, f"no satisfiability witness: {file}.v not compiled ({out} missing or older than {v})"
        otext = read(out)
        err = first_error_line(otext, file + ".v")
        return False, (f"no satisfiability witness at this table: {name} does not compile (Entry{rowid}.adm is not "
                       f"FrontendTable.big_A, or Bridge.FrontendTable is not at the row's Bridge.ImportStep; "
                       + (f"{file}.v:{err}: " if err else "no line: ") + f"{first_error_text(otext)})")
    glob = v[:-2] + ".glob"
    libs = set(re.findall(r"^R\d+:\d+ (\S+) <> <> lib$", read(glob), re.M)) if mtime(glob) is not None else set()
    if "Bridge.FrontendTable" not in libs:
        return False, f"no satisfiability witness: {glob} does not record Bridge.FrontendTable among the libraries {file}.v loaded"
    problems, n = inputs.check(v, f"Release.{file}")
    if problems:
        return False, f"no satisfiability witness: {name}: {more(problems)}"
    ok, why = recheck(where, "Release", file, f"{tag}_adm_sat", v + "o", lists)
    if not ok:
        return False, f"no satisfiability witness: {name}: {why}"
    return True, (f"satisfiable: {name} (Qed: FrontendTable.big_nat_satisfiable rewritten by {tag}_adm_big, Entry{rowid}.adm "
                  f"= big_A, in one kernel-checked theorem at the row compose's one Bridge.ImportStep; its .vo not older "
                  f"than its {n} inputs, Bridge.FrontendTable of --witness among them; {why}) at the compiled witness "
                  f"({w_text}): one semantics ES with extcall_properties at every name and signature meets {ADM_HYPS} "
                  f"at Entry{rowid}.adm, each stated over it (Satisfiable.row_at, rename_at), at big_rows")


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
