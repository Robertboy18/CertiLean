#!/usr/bin/env python3
"""Certification and `computes` over a declared list of imported functions.

The declared list (default `scripts/corpus.tsv`) is a tab-separated file: lines starting with `#`
describe the list (they open the table), then a header line and one line per function with the
columns
  group      the corpus module of the function (functions of one group share a module, at most
             `limit` `computes` instances per module: <group>, or <group>1, <group>2, ...)
  module     the module that declares the function
  function   the full name of the function (a private name `_private.M.0.n` is written `n`)
  types      its argument types, separated by commas; the argument of each is the one of the
             table `ARGUMENTS` below (the same for every function)
  arguments  (optional) the arguments of the call as Lean terms, used instead of `types`
  short      (optional) the namespace of its instance under the namespace of the instances, when
             not the last component of the function
  source     (optional) a label of the reason it is declared; the table counts each label
  limit      (optional) the most `computes` instances of a module of its group (default 6); the
             rows of a group that give it give the same.
  absent     (optional) the Lean versions whose library lacks the function, separated by commas
             (a version is its major and minor number, `4.36`); empty when every version has it.
  rejected   (optional) the Lean versions at which `certilean` rejects the function while the
             baseline certifies it, separated by commas: there the row stays declared and counts
             as `R` with the message recorded there (`certify@V`, which must be a rejection), and
             its module is left out of the package, as the module of an absent row is.
             In the published comparison these exclusions form whole modules, which `excluded`
             names. At a newer package pin an absent row is checked where it used to occur;
             other rows in that module retain their witnesses and their module name.
  heartbeats (optional) the `maxHeartbeats` of the commands of the row, for a function whose
             certification takes more than the default 200000; the generated module runs them
             in a `section` that sets it.
At each measured version, the package leaves out the modules of the rows absent or rejected there.
At the baseline (Lean 4.35) every row is kept,
and a list with a row absent or rejected there is refused.
The outcome of each function, the message of each command, is kept in `<list>.out.tsv`, which
`read` fills from the output of the elaboration; the modules and the table `<list>.md` are
generated from the list and its outcomes.
The saved comparison covers the baseline and the versions in `BUILT`. The package pin in
`lean-toolchain` selects the default version for new measurements, not the version of old data.
`read --lean V` keeps the outcomes of an elaboration at V apart (the kinds
`certify@V`, `probe@V`, ... of `<list>.out.tsv`), and `probe`, `deprecated` and `theorems` with
`--lean V` write their modules for the rows kept at V. The generator compares, at every version,
the outcomes of `certilean` and of the probe with those at the baseline: where only the
count of the `#assert_axioms` report of `certilean` differs, the module drops the infos of
that command (`#guard_msgs (drop info, check all)`, which still fails on any error or warning) and
a comment names each count; any other difference (a rejection at one version only, another row of
the call) is refused, as is a row without these outcomes at a version where it is kept. A
`computes_witness` rejected at a version, with another or no outcome at the baseline, is refused
too, and so is one accepted at a version and rejected at the baseline.
At a newer package pin, a recorded count for the same declaration is guarded exactly; a change
to the rest of its certification message is refused. This does not confirm an assembly witness.
The phases are derived per version from the outcomes recorded there: the modules follow those at
the baseline, and the table counts at each version only the witnesses confirmed there (a witness
without an outcome at a version, or not confirmed by its module, is pending there; one killed
there is `K` there; one that no corpus module kept there checks is `untested` there), and the
`existing` instances, which the build of the package checks at every version.
A row whose arguments are one enumeration of the table `LAST` has a second witness
`<N>.<short>.last` at the last constructor of the enumeration, beside the first one (whose
statements it leaves unchanged): `read` records its outcome as the kind `last`, which takes its
phase by the rules of the witness and is compared across the versions as the witness is; a
module leaves it out where it or the first one is rejected at the baseline, and the table records
it.

Run from the package root, with `--list <file>` (default scripts/corpus.tsv), `--prefix <P>`
(modules CertiLeanAsm/Witness/Corpus/<P><group>.lean, default empty) and `--namespace <N>` (the
namespace of the instances, default CertiLean.Corpus), and `--lean V` (the Lean version of `read`,
`probe`, `deprecated`, `theorems` and `targets`, default the toolchain of the package):
  python3 scripts/corpus.py [options] probe       write the probe modules Probe/<P><group>.lean
        (like every scratch module, outside the lib glob `CertiLeanAsm.+`: a build of the package never
        builds them): `certilean f`, then `computes_witness` with the field
        `(row := probe)`, which stops at the row of the type of the call (or its rejection), before
        any return theorem is tried and any kernel check; print their module names
  python3 scripts/corpus.py [options] deprecated  write the scratch module Probe/<P>Deprecated.lean,
        which logs, per declared function, the constants of its call (the function, resolved as
        `certilean` resolves it, and the terms of its arguments) that are `@[deprecated]`
        (`read` its log); a corpus module sets `linter.deprecated` to false exactly when one of its
        calls names one
  python3 scripts/corpus.py [options] read LOG...  read the messages of the elaboration of probe,
        deprecation or corpus modules (the output of the one-module check: its `== <module>` line,
        the messages of `lean` and the line of `/usr/bin/time`, one module per log) into the
        outcomes. A message is a command's when it lies in the text of a `certilean` or
        `computes_witness` command (or names its `#guard_msgs`); any other message (an import
        error, a message of another file) is kept as a diagnostic of the module. A command of a
        corpus module without a message elaborated only when `lean` exited with status 0 and the
        module has no error outside its commands; otherwise it is `unconfirmed` (still pending),
        or not finished when the check was stopped (`--timeout <s>`, default 900, the time limit
        of the check, is recorded) or killed by a signal (the memory limit)
  python3 scripts/corpus.py [options]             write the corpus modules and the table, and beside
        each corpus module with a `computes` instance its front-end module
        CertiLeanAsm/FrontEnd/Witness/Corpus/<P><group>.lean, which imports it and
        `CertiLeanAsm.FrontEnd.Corpus` and has one `front_end_computes` per instance, in the order of the
        corpus module (`computesC`, its `computes` with CompCert's C compiler as the compile premise);
        print the names of the corpus modules, then on a second line those of the front-end modules,
        and name each module of CertiLeanAsm/Witness that adds by `certilean_record` the recording of a
        function that a corpus module certifies without being imported there (the two recordings
        clash: that module imports the corpus module instead)
  python3 scripts/corpus.py [options] excluded V  print the corpus modules to leave out at the Lean
        version V (`4.36`), one file per line relative to the package root: the modules of the
        rows absent or rejected at V, then the front-end modules of those modules (which import
        them), then every other module of CertiLeanAsm/ that imports one of these, directly or through
        another (`importers`); fail when a module mixes those rows and kept rows, or when such a row
        is certified in a module that the script does not write. At a newer package pin the
        generator checks the missing declarations within their modules; no files are excluded.
  python3 scripts/corpus.py [options] theorems    write the scratch module Probe/<P>Theorems.lean,
        which imports the corpus modules and logs the public theorems each adds (`read` its log)
  python3 scripts/corpus.py [options] targets     print the audit lines of the corpus modules: one
        `import` per module, then one `#print axioms` per public theorem that they add (the
        theorems of `certilean`, `f.certified.*`, and of `computes_witness`, `<N>.<short>.*`),
        from the log of the theorems module (with `--lean V`, of its elaboration at V)

Phases: `R` (`certilean` rejects), `W` (`computes_witness` rejects before the kernel: in the
probe, the type of the call; in the corpus module, an error of `computes_witness`, `uncurry%` or
`returns_arguments%`, for example no return theorem taken), `K` (a kernel check of a premise
fails, or any other error of the command; or its module is stopped at the time or memory limit
of the check before its end, so not finished: kept out of the modules, recorded in the table; to try
it again, for example after a fix, remove its `witness` lines from `<list>.out.tsv`: it is pending
again and its module gets the witness),
`accepted` (`computes` elaborates), `existing` (certified in CertiLeanAsm/Certify.lean or in a module of
CertiLeanAsm/Witness, with a `computes` instance in a module of CertiLeanAsm/Witness, so not certified
again; the table shows the call of that instance; `existing` at every version, where the build
of the package checks that module), `pending` (the probe accepts it; its corpus
module is not elaborated yet, or its last elaboration did not confirm it), `unknown` (not probed
yet), `untested` (at a version after the baseline only: no corpus module kept there checks the
witness, as for a row `K` or `unknown` at the baseline or a second witness that its module leaves
out; the reason gives its phase there).

Every command refuses to run while CertiLeanAsm/Witness/Corpus/Probe exists: older versions of the
script wrote their scratch modules there, inside the lib glob `CertiLeanAsm.+`, so a build of the
package would build them with their expected errors.
"""

import argparse
import itertools
import os
import re
import sys
import textwrap

LICENSE = ('/-\n'
           'Copyright (c) 2026 Robert Joseph George. All rights reserved.\n'
           'Released under Apache 2.0 license as described in the file LICENSE.\n'
           'Authors: Robert Joseph George\n'
           '-/')

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OUTDIR = os.path.join(ROOT, 'CertiLeanAsm', 'Witness', 'Corpus')
# the front-end modules, one beside each corpus module with a `computes` instance
FRONTDIR = os.path.join(ROOT, 'CertiLeanAsm', 'FrontEnd', 'Witness', 'Corpus')
SCRATCH = os.path.join(ROOT, 'Probe')
# the scratch directory of older versions of the script, inside the lib glob `CertiLeanAsm.+`
OLD_SCRATCH = os.path.join(OUTDIR, 'Probe')
PER_MODULE = 6
# set by `main` from the command line
DECLARED = OUT = TABLE = None
PREFIX = ''
NAMESPACE = 'CertiLean.Corpus'
TIMEOUT = 900
# the Lean version of `--lean` (default the toolchain of the package), set by `main`
LEAN = None
BASELINE = '4.35'
# the other Lean versions in the published comparison
BUILT = ('4.36',)
MEASURED = (BASELINE, *BUILT)
# the guard of a `certilean` whose `#assert_axioms` count differs between versions
DROP = '#guard_msgs (drop info, check all) in'

# The argument of each type: one table, used for every function.
ARGUMENTS = {
    'UInt8': '7',
    'UInt16': '300',
    'UInt32': '70000',
    'UInt64': '1099511627781',  # 2^40 + 5
    'USize': '(USize.ofNat32 9 (by decide))',
    'Bool': 'true',
    'Char': "'a'",
    'Int8': '(-3)',
    'Int16': '(-3)',
    'Int32': '(-3)',
    'Int64': '(-3)',
    'Option UInt32': '(some (70000 : UInt32))',
    # enumerations: the first constructor (`private% c` for a private one, `CertiLeanAsm.Words`)
    'Ordering': 'Ordering.lt',
    'Std.Http.Protocol.H1.Direction': 'Std.Http.Protocol.H1.Direction.receiving',
    'Std.Broadcast.Error': 'Std.Broadcast.Error.closed',
    'Std.CloseableChannel.Error': 'Std.CloseableChannel.Error.closed',
    'Std.Tactic.BVDecide.BVBinOp': 'Std.Tactic.BVDecide.BVBinOp.and',
    'Std.Tactic.BVDecide.Gate': 'Std.Tactic.BVDecide.Gate.and',
    'Std.Time.Weekday': 'Std.Time.Weekday.monday',
    'Std.Time.DayPeriod': 'Std.Time.DayPeriod.am',
    'Std.Time.ExtendedDayPeriod': 'Std.Time.ExtendedDayPeriod.midnight',
    'Float.Model.UnpackedFloat.Sign': 'Float.Model.UnpackedFloat.Sign.negative',
    'Std.Format.FlattenBehavior': 'Std.Format.FlattenBehavior.allOrNone',
    'ByteArray.utf8DecodeChar?.FirstByte': 'ByteArray.utf8DecodeChar?.FirstByte.invalid',
    'Lean.Meta.ApplyNewGoals': 'Lean.Meta.ApplyNewGoals.nonDependentFirst',
    'Lean.Meta.EtaStructMode': 'Lean.Meta.EtaStructMode.all',
    'Lean.Meta.TransparencyMode': 'Lean.Meta.TransparencyMode.all',
    'IO.FS.FileType': 'IO.FS.FileType.dir',
    'IO.FS.Mode': 'IO.FS.Mode.read',
    'IO.Process.Stdio': 'IO.Process.Stdio.piped',
    'IO.TaskState': 'IO.TaskState.waiting',
    'Std.Async.Signal': 'Std.Async.Signal.sighup',
    'Std.Async.UDP.Membership': 'Std.Async.UDP.Membership.leaveGroup',
    'Std.Http.Body.Full.State': '(private% Std.Http.Body.Full.State.ready)',
    'Std.Http.Method': 'Std.Http.Method.acl',
    'Std.Http.Version': 'Std.Http.Version.v10',
    'Std.Http.Protocol.H1.RedirectBodyAction': 'Std.Http.Protocol.H1.RedirectBodyAction.empty',
    'Std.Net.AddressFamily': 'Std.Net.AddressFamily.ipv4',
    'Std.Tactic.BVDecide.BVBinPred': 'Std.Tactic.BVDecide.BVBinPred.eq',
    'Std.Tactic.BVDecide.LRAT.Internal.AssignValue': 'Std.Tactic.BVDecide.LRAT.Internal.AssignValue.unassigned',
    'Lean.Elab.Tactic.BVDecide.SolverMode': 'Lean.Elab.Tactic.BVDecide.SolverMode.proof',
    'Std.Time.Year.Era': 'Std.Time.Year.Era.bce',
    'Std.Time.Reason': '(private% Std.Time.Reason.yes)',
    'Std.Time.OffsetO': 'Std.Time.OffsetO.short',
    'Std.Time.OffsetX': 'Std.Time.OffsetX.hour',
    'Std.Time.OffsetZ': 'Std.Time.OffsetZ.hourMinute',
    'Std.Time.Text': 'Std.Time.Text.short',
    'Std.Time.ZoneId': 'Std.Time.ZoneId.unknown',
    'Std.Time.ZoneName': 'Std.Time.ZoneName.short',
    'Std.Time.HourMarker': 'Std.Time.HourMarker.am',
    'Std.Time.TimeZone.StdWall': 'Std.Time.TimeZone.StdWall.wall',
    'Std.Time.TimeZone.UTLocal': 'Std.Time.TimeZone.UTLocal.ut',
}

# The last constructor of each enumeration of `ARGUMENTS`, whose entry there is the first (each read
# from the environment, the last of the constructors of the inductive type): a row whose arguments are
# one of these enumerations gets a second witness `<short>.last` at it (`last`). `Bool` is not here: its
# argument `true` is its last constructor.
LAST = {
    'Ordering': 'Ordering.gt',
    'Std.Http.Protocol.H1.Direction': 'Std.Http.Protocol.H1.Direction.sending',
    'Std.Broadcast.Error': 'Std.Broadcast.Error.notSubscribed',
    'Std.CloseableChannel.Error': 'Std.CloseableChannel.Error.alreadyClosed',
    'Std.Tactic.BVDecide.BVBinOp': 'Std.Tactic.BVDecide.BVBinOp.umod',
    'Std.Tactic.BVDecide.Gate': 'Std.Tactic.BVDecide.Gate.or',
    'Std.Time.Weekday': 'Std.Time.Weekday.sunday',
    'Std.Time.DayPeriod': 'Std.Time.DayPeriod.midnight',
    'Std.Time.ExtendedDayPeriod': 'Std.Time.ExtendedDayPeriod.evening',
    'Float.Model.UnpackedFloat.Sign': 'Float.Model.UnpackedFloat.Sign.positive',
    'Std.Format.FlattenBehavior': 'Std.Format.FlattenBehavior.fill',
    'ByteArray.utf8DecodeChar?.FirstByte': 'ByteArray.utf8DecodeChar?.FirstByte.threeMore',
    'Lean.Meta.ApplyNewGoals': 'Lean.Meta.ApplyNewGoals.all',
    'Lean.Meta.EtaStructMode': 'Lean.Meta.EtaStructMode.none',
    'Lean.Meta.TransparencyMode': 'Lean.Meta.TransparencyMode.implicit',
    'IO.FS.FileType': 'IO.FS.FileType.other',
    'IO.FS.Mode': 'IO.FS.Mode.append',
    'IO.Process.Stdio': 'IO.Process.Stdio.null',
    'IO.TaskState': 'IO.TaskState.finished',
    'Std.Async.Signal': 'Std.Async.Signal.sigsys',
    'Std.Async.UDP.Membership': 'Std.Async.UDP.Membership.enterGroup',
    'Std.Http.Body.Full.State': '(private% Std.Http.Body.Full.State.closed)',
    'Std.Http.Method': 'Std.Http.Method.versionControl',
    'Std.Http.Version': 'Std.Http.Version.v30',
    'Std.Http.Protocol.H1.RedirectBodyAction': 'Std.Http.Protocol.H1.RedirectBodyAction.replay',
    'Std.Net.AddressFamily': 'Std.Net.AddressFamily.ipv6',
    'Std.Tactic.BVDecide.BVBinPred': 'Std.Tactic.BVDecide.BVBinPred.ult',
    'Std.Tactic.BVDecide.LRAT.Internal.AssignValue': 'Std.Tactic.BVDecide.LRAT.Internal.AssignValue.false',
    'Lean.Elab.Tactic.BVDecide.SolverMode': 'Lean.Elab.Tactic.BVDecide.SolverMode.default',
    'Std.Time.Year.Era': 'Std.Time.Year.Era.ce',
    'Std.Time.Reason': '(private% Std.Time.Reason.optional)',
    'Std.Time.OffsetO': 'Std.Time.OffsetO.full',
    'Std.Time.OffsetX': 'Std.Time.OffsetX.hourMinuteSecondColon',
    'Std.Time.OffsetZ': 'Std.Time.OffsetZ.hourMinuteSecondColon',
    'Std.Time.Text': 'Std.Time.Text.twoLetterShort',
    'Std.Time.ZoneId': 'Std.Time.ZoneId.full',
    'Std.Time.ZoneName': 'Std.Time.ZoneName.full',
    'Std.Time.HourMarker': 'Std.Time.HourMarker.pm',
    'Std.Time.TimeZone.StdWall': 'Std.Time.TimeZone.StdWall.standard',
    'Std.Time.TimeZone.UTLocal': 'Std.Time.TimeZone.UTLocal.local',
}

ENTRY = '(entry := LP64ClightContext.sourceIdentifier "certilean_entry")'
TEMP = '(temp := LP64ClightContext.freshIdentifier 0)'
WIDTH = 100
# the function of a `(call := ...)` line
CALL = re.compile(r'\(call := ([^\s)]+)')
PROBE_OK = re.compile(r'^error: computes_witness: \(row := probe\) but the call (.*) has the row (\w+)$', re.S)
PRE_KERNEL = ('error: computes_witness:', 'error: uncurry%:', 'error: returns_arguments%:')
THEOREMS = re.compile(r'^theorems of (CertiLeanAsm\.Witness\.Corpus\.\S+): ?(.*)$')
AXIOMS = re.compile(r'^#assert_axioms: checked \d+, all within \[.*\]$')
COUNT = re.compile(r'^info: #assert_axioms: checked (\d+)(, all within \[.*\])$')
# a message of `lean`: its file (absolute, or relative to the package root), line, column
MESSAGE = re.compile(r'^(\S+\.lean):(\d+):(\d+): (error|warning|info)(?:\([^)]*\))?: ?(.*)$')
TIMING = re.compile(r' wall [\d.]+ s rss \d+ KB$')
EXITED = re.compile(r'^Command exited with non-zero status (\d+)$')
SIGNAL = re.compile(r'^Command terminated by signal (\d+)$')
DEPRECATED = re.compile(r'^deprecated of (\S+): ?(.*)$')
COMMAND = re.compile(r'(certilean|computes_witness) ')


def rel(path):
    return os.path.relpath(path, ROOT)


def version(v):
    """A Lean version as its major and minor number (`4.36.0` and `v4.36` give `4.36`)."""
    m = re.match(r'v?(\d+)\.(\d+)(?:\.\S*)?$', v.strip())
    if not m:
        sys.exit(f'corpus.py: {v!r} is not a Lean version (major.minor)')
    return f'{m.group(1)}.{m.group(2)}'


def order(v):
    return tuple(int(x) for x in v.split('.'))


def toolchain():
    """The Lean version of the package (`lean-toolchain`), independent of the saved observations."""
    with open(os.path.join(ROOT, 'lean-toolchain')) as f:
        m = re.search(r':v?(\d+\.\d+)', f.read())
    if not m:
        sys.exit('corpus.py: lean-toolchain names no release version')
    return m.group(1)


def partition(row):
    """Keep the module boundaries used by the published theorem inventories."""
    return tuple((v in row['absent'], v in row['rejected']) for v in BUILT)


def at(kind, v=None):
    """The key of the outcome `kind` at the Lean version `v` (default `--lean`): `kind` at the
    baseline, `kind@v` at every other version, including a newer package pin."""
    v = v or LEAN or toolchain()
    return kind if v == BASELINE else f'{kind}@{v}'


def source_module(r, v=None):
    """The source import at `v`; a module@V column records a move from the baseline."""
    return r.get(f'module@{v or LEAN or toolchain()}') or r['module']


def source_row(r, v):
    """Resolve the callable at this pin without reusing the predecessor's outcomes."""
    fn = r.get(f'successor@{v}')
    relation = r.get(f'relation@{v}')
    if bool(fn) != bool(relation):
        sys.exit(f"corpus.py: {r['function']}: successor@{v} and relation@{v} must occur together")
    leading = r.get(f'leading@{v}')
    if not fn and not leading:
        return r
    result = dict(r, leading=leading)
    if fn:
        result.update(predecessor=r['function'], function=fn, short=fn.rsplit('.', 1)[-1],
                      relation=relation, pin=v, absent=(), rejected=())
    result['call'] = call(result)
    return result


def source_rows(rows, v):
    active = [source_row(r, v) for r in rows]
    for field in ('function', 'short'):
        values = [r[field] for r in active]
        if len(set(values)) != len(values):
            sys.exit(f'corpus.py: duplicate {field} at Lean {v}')
    return active


def left(r):
    """The Lean versions whose package leaves out the module of the row `r`: those at which it is
    absent or rejected."""
    return tuple(sorted(set(r['absent']) | set(r['rejected']), key=order))


def kept(rows, v):
    """The active assembly rows at `v`; a retirement is not a source declaration's absence."""
    return [r for r in rows if v not in r['absent'] and not r.get(f'retired@{v}')]


def lean(vs):
    return 'Lean ' + ' and '.join(vs)


def description():
    with open(DECLARED) as f:
        return [l[1:].strip() for l in f if l.startswith('#')]


def declared():
    with open(DECLARED) as f:
        lines = [l.rstrip('\n') for l in f if not l.startswith('#') and l.strip()]
    keys = lines[0].split('\t')
    base = BASELINE
    rows = []
    for l in lines[1:]:
        r = dict(zip(keys, l.split('\t')))
        r['types'] = [t for t in r.get('types', '').split(',') if t]
        r['short'] = r.get('short') or r['function'].split('.')[-1]
        r['source'] = r.get('source') or 'declared'
        r['absent'] = tuple(sorted({version(v) for v in r.get('absent', '').split(',') if v.strip()},
                                   key=order))
        r['rejected'] = tuple(sorted({version(v) for v in r.get('rejected', '').split(',') if v.strip()},
                                     key=order))
        for field, reason in r.items():
            if field.startswith('retired@') and reason:
                pin = field.removeprefix('retired@')
                if pin in MEASURED or pin != toolchain() or pin in left(r) or r.get(f'successor@{pin}'):
                    sys.exit(f"corpus.py: {r['function']}: incompatible assembly retirement at Lean {pin}")
        if base in r['absent'] or base in r['rejected']:
            sys.exit(f"corpus.py: {r['function']}: absent or rejected at the baseline {base}, "
                     'where every row is kept')
        if set(r['rejected']) - set(BUILT):
            sys.exit(f"corpus.py: {r['function']}: rejection outside the measured comparison")
        if any(v not in MEASURED and v != toolchain() for v in r['absent']):
            sys.exit(f"corpus.py: {r['function']}: absence outside the comparison and package pin")
        if any(r.get(f'successor@{v}') for v in r['absent'] if v not in MEASURED):
            sys.exit(f"corpus.py: {r['function']}: the package pin has a successor for an absent row")
        if set(r['absent']) & set(r['rejected']):
            sys.exit(f"corpus.py: {r['function']}: both absent and rejected at "
                     f"{sorted(set(r['absent']) & set(r['rejected']))}")
        if r.get('heartbeats') and not r['heartbeats'].isdigit():
            sys.exit(f"corpus.py: {r['function']}: heartbeats {r['heartbeats']!r} is not a number")
        if not r.get('arguments'):
            unknown = [t for t in r['types'] if t not in ARGUMENTS]
            if unknown:
                sys.exit(f"corpus.py: {r['function']}: no argument of the types {unknown}")
        rows.append(r)
    shorts = [r['short'] for r in rows]
    dup = sorted({s for s in shorts if shorts.count(s) > 1})
    if dup:
        sys.exit(f'corpus.py: short names used twice: {dup}')
    return rows


def outcomes():
    out = {}
    if os.path.exists(OUT):
        with open(OUT) as f:
            for l in f:
                if l.startswith('#') or not l.strip():
                    continue
                fn, kind, *text = l.rstrip('\n').split('\t')
                # Historical reports use the module prefix from before the package rename.
                if fn.startswith('@CertiLean.Witness.'):
                    fn = '@CertiLeanAsm.Witness.' + fn[len('@CertiLean.Witness.'):]
                if kind in out.get(fn, {}):
                    sys.exit(f'corpus.py: duplicate outcome for {fn} {kind}')
                out.setdefault(fn, {})[kind] = '\t'.join(text).replace('\\n', '\n')
    return out


def write_outcomes(out):
    # the rows of a module are kept while its file exists (an earlier module of a split group goes)
    out = {k: v for k, v in out.items()
           if not k.startswith('@') or os.path.exists(os.path.join(ROOT, *k[1:].split('.')) + '.lean')}
    with open(OUT, 'w') as f:
        f.write('# Written by scripts/corpus.py read: per function, the message of each command\n')
        f.write('# (certify: certilean; witness: computes_witness; probe: computes_witness\n')
        f.write('# with (row := probe)), newlines escaped as \\n; a kind kind@V is its message at\n')
        f.write(f'# the Lean version V, the kind alone at the measured baseline Lean {BASELINE}.\n')
        for fn in sorted(out):
            for kind in sorted(out[fn]):
                text = out[fn][kind].replace('\n', '\\n')
                # an empty message (a module without public theorems) leaves the third column out
                f.write(f'{fn}\t{kind}' + (f'\t{text}' if text else '') + '\n')


def ident(fn):
    """The identifier of a declaration: a private name `_private.M.0.n` is written `n`."""
    m = re.match(r'_private\.(?:[^.]+\.)*?0\.(.*)$', fn)
    return m.group(1) if m else fn


def application(r, args):
    return ' '.join(part for part in (ident(r['function']), r.get('leading'), args) if part)


def call(r):
    return application(r, r.get('arguments') or ' '.join(ARGUMENTS[t] for t in r['types']))


def last(r):
    """The call of the row `r` at the last constructor of its argument (`LAST`), for a row whose
    arguments are one enumeration of that table; else None."""
    types = r.get('types', [])
    if r.get('arguments') or len(types) != 1 or types[0] not in LAST:
        return None
    return application(r, LAST[types[0]])


def seconds(rows):
    """The names of the second witnesses of the rows (`last`)."""
    return {f"{NAMESPACE}.{r['short']}.last" for r in rows if last(r)}


def balanced(text, i):
    """The text from `i` to the parenthesis that closes at depth 0, its spaces collapsed."""
    depth, j = 0, i
    while j < len(text) and (depth > 0 or text[j] != ')'):
        depth += {'(': 1, ')': -1}.get(text[j], 0)
        j += 1
    return ' '.join(text[i:j].split())


def witness_modules():
    """The modules of CertiLeanAsm/Witness (not those of its directories), with their texts."""
    wdir = os.path.join(ROOT, 'CertiLeanAsm', 'Witness')
    return [('CertiLeanAsm.Witness.' + name[:-5], open(os.path.join(wdir, name)).read())
            for name in sorted(os.listdir(wdir)) if name.endswith('.lean')]


def existing():
    """The functions certified outside the corpus, each with the module that certifies it
    (CertiLeanAsm/Certify.lean or a module of CertiLeanAsm/Witness), and for each function the module of
    CertiLeanAsm/Witness with a `computes` instance of it and the call of that instance (a command
    under `#guard_msgs` with an error is one only when the error is of `every`, after `computes`)."""
    certified = {}
    sources = [('CertiLeanAsm.Certify', open(os.path.join(ROOT, 'CertiLeanAsm', 'Certify.lean')).read())]
    for mod, text in sources + witness_modules():
        lines = text.split('\n')
        for i, l in enumerate(lines):
            m = re.match(r'certilean (\S+)$', l)
            if m and i >= 2 and (lines[i - 1] == '#guard_msgs in' and lines[i - 2].startswith('/-- info:')
                                 or lines[i - 1] == DROP):
                certified.setdefault(m.group(1), mod)
    instances = {}
    for mod, text in witness_modules():
        for m in re.finditer(r'(?:^/--((?:(?!-/).)*)-/\n#guard_msgs in\n)?^computes_witness \S+\n\s*\(call := ',
                             text, re.M | re.S):
            # a guarded command adds `computes` only when its error is one of `every`, after it
            if m.group(1) is not None and 'error:' in m.group(1) and \
                    not re.search(r'error: computes_witness: `every`:', m.group(1)):
                continue
            c = balanced(text, m.end())
            instances.setdefault(c.split()[0], (mod, c))
    return certified, instances


def recorded():
    """Per function, the modules of CertiLeanAsm/Witness that add its recording by `certilean_record`,
    each with the corpus modules that it imports."""
    rec = {}
    for mod, text in witness_modules():
        imp = set(re.findall(r'^import CertiLeanAsm\.Witness\.Corpus\.(\S+)$', text, re.M))
        for fn in re.findall(r'^certilean_record (\S+)$', text, re.M):
            rec.setdefault(fn, []).append((mod, imp))
    return rec


def phase(r, out, certified, instances, v):
    """The phase of the row `r` at the Lean version `v`, from the outcomes recorded there, and its
    message (for `accepted`, the probe's message): a witness without an outcome at `v` is
    pending there."""
    fn = r['function']
    o = {kind: out.get(fn, {}).get(at(kind, v)) for kind in ('certify', 'probe', 'witness')}
    if fn in certified and fn in instances:
        return 'existing', instances[fn][0]
    if fn not in certified:
        c = o['certify']
        if c is None:
            return 'unknown', ''
        if c.startswith('error: '):
            return 'R', c[len('error: '):]
    p, w = o['probe'], o['witness']
    if p is None:
        return 'unknown', ''
    if not PROBE_OK.match(p):
        return 'W', p[len('error: '):]
    return judge(w, p)


def judge(w, p):
    """The phase of a witness from its outcome `w` (None: none recorded) and the probe's message `p`."""
    if w is None or w.startswith('unconfirmed: '):
        return 'pending', p
    if w.startswith(PRE_KERNEL):
        return 'W', w[len('error: '):]
    if w.startswith('killed: '):
        return 'K', 'not finished: its corpus module was ' + w[len('killed: '):]
    if w != 'ok':
        return 'K', w[len('error: '):] if w.startswith('error: ') else w
    return 'accepted', p


def last_phase(r, out, v):
    """The phase of the second witness of the row `r` (`last`) at the Lean version `v`, from its
    outcome `last` there by the rules of `judge`; None for a row without one."""
    if last(r) is None:
        return None
    return judge(out.get(r['function'], {}).get(at('last', v)), '')


def second(r):
    """Whether the module of the row `r` has its second witness: the row has one (`last`), its
    witness is accepted or pending at the baseline, and so is its second witness (one rejected there
    is left out, the table records it)."""
    outcome = r.get('lasts', {}).get(r.get('pin', BASELINE))
    return r['phase'] in ('accepted', 'pending') and outcome is not None \
        and outcome[0] in ('accepted', 'pending')


def emits(r):
    """The witnesses that the corpus module of the row `r` writes: `witness` when its phase at the
    baseline is `W` (under `#guard_msgs` with its message), `accepted` or `pending`, and `last`
    (its second witness) when `second(r)`."""
    return (('witness',) if r['phase'] in ('W', 'accepted', 'pending') else ()) + \
        (('last',) if second(r) else ())


def row_of(probe):
    """The row of the call, from the probe's message."""
    m = PROBE_OK.match(probe)
    return m.group(2) if m else None


def guard(kind, text):
    """The `#guard_msgs` docstring of the message `text` of severity `kind`, its lines broken at
    single spaces to the width (`#guard_msgs` reads a newline as a space)."""
    out = []
    for n, line in enumerate(text.split('\n')):
        prefix = f'/-- {kind}: ' if n == 0 else ''
        cur = prefix + line
        while len(cur) > WIDTH:
            cut = next((i for i in range(WIDTH, len(prefix), -1)
                        if cur[i] == ' ' and cur[i - 1] != ' ' and cur[i + 1:i + 2] not in ('', ' ')), -1)
            if cut < 0:
                break
            out.append(cur[:cut])
            cur = cur[cut + 1:]
            prefix = ''
        out.append(cur)
    if len(out[-1]) + 3 > WIDTH:
        out.append('-/')
    else:
        out[-1] += ' -/'
    return '\n'.join(out)


def wrap(lines):
    """Lines of a docstring broken at spaces to the width; an item `- ` continues indented."""
    out = []
    for l in lines:
        indent = '  ' if l.startswith('- ') else ''
        while len(l) > WIDTH:
            cut = l.rfind(' ', 0, WIDTH + 1)
            if cut <= len(indent):
                break
            out.append(l[:cut])
            l = indent + l[cut + 1:]
        out.append(l)
    return out


def imports(rows):
    mods = sorted(m for m in {source_module(r) for r in rows} if not m.startswith('Init'))
    return ['import CertiLeanAsm.Certify', 'import CertiLeanAsm.Entry'] + [f'import {m}' for m in mods]


def witness(r, extra='', second=False):
    """The `computes_witness` command of the row `r` at its call, or with `second` its second witness
    `<short>.last` at the last constructor of its argument (`last`)."""
    name, c = (r['short'] + '.last', last(r)) if second else (r['short'], call(r))
    return '\n'.join([f"computes_witness {NAMESPACE}.{name}",
                      f"  (call := {c})", f"  {ENTRY}", f"  {TEMP}" + extra])


def header():
    return (LICENSE + '\n\n'
            f'-- Generated by scripts/corpus.py from {rel(DECLARED)} and {rel(OUT)}; '
            'do not edit by hand.')


def groups(rows):
    gs = {}
    for r in rows:
        gs.setdefault(r['group'], []).append(r)
    return gs


def scratch(name):
    """The file and the module name of the scratch module `name` (a probe, theorems or deprecation
    module): Probe/<name>.lean at the package root, outside the lib glob `CertiLeanAsm.+`, so that a
    build of the package never builds it."""
    return os.path.join(SCRATCH, name + '.lean'), 'Probe.' + name


def old_scratch():
    """Fails while the scratch directory of older versions of the script exists: the package build
    covers it (the lib glob `CertiLeanAsm.+`) and would build its modules with their expected errors;
    its files are not this script's to delete."""
    if os.path.isdir(OLD_SCRATCH):
        sys.exit(f'corpus.py: {rel(OLD_SCRATCH)} holds the scratch modules of an older corpus.py, which '
                 'the build of the package builds (the lib glob `CertiLeanAsm.+`) with their expected '
                 'errors: move it out of the package; the scratch modules are now under '
                 f'{rel(SCRATCH)}/')


def write_scratch(name, text):
    """Writes the scratch module `name` with the text `text`; returns its module name."""
    path, module = scratch(name)
    os.makedirs(SCRATCH, exist_ok=True)
    open(path, 'w').write(text)
    return module


def probe():
    rows = kept(source_rows(declared(), LEAN), LEAN)
    certified, instances = existing()
    names = []
    for g, rs in groups([r for r in rows
                         if not (r['function'] in certified and r['function'] in instances)]).items():
        for k in range(0, len(rs), 8):
            chunk = rs[k:k + 8]
            name = PREFIX + g + (str(k // 8 + 1) if len(rs) > 8 else '')
            text = [header()] + imports(chunk) + [
                '', '/-! A probe of the corpus: certification, and the row of `computes_witness`. -/', '',
                'open CertiLean.EmitC', '']
            for r in chunk:
                row = [f"certilean {ident(r['function'])}", ''] if r['function'] not in certified else []
                text += scoped(r, row + [witness(r, ' (row := probe)'), ''])
            names.append(write_scratch(name, '\n'.join(text)))
    print(' '.join(names))


def own(path, mpath):
    """Whether the file of a message (absolute, or relative to the package root) is the module's
    source `mpath` (also under another root: the path ends with its path in the package)."""
    p = os.path.normpath(os.path.join(ROOT, path))
    return p == mpath or p.endswith(os.sep + rel(mpath))


def where(path):
    """The file of a message as recorded: relative to the package root, or its name when it lies
    outside the package."""
    p = os.path.normpath(os.path.join(ROOT, path))
    return rel(p) if p.startswith(ROOT + os.sep) else os.path.basename(p)


def command(src, line, first):
    """The line (from 0) of the command of `src` that a message at `line` (from 1) belongs to:
    the command whose text (up to the next empty line) contains the line, or, for a `#guard_msgs`
    whose docstring does not match, the command after it; None for any other line."""
    k = line - 1
    if first.startswith('❌'):
        while k < len(src) and not COMMAND.match(src[k]):
            k += 1
        return k if k < len(src) else None
    j = min(k, len(src) - 1)
    while j >= 0 and not COMMAND.match(src[j]):
        j -= 1
    if j < 0 or any(not src[x].strip() for x in range(j, min(k, len(src) - 1) + 1)):
        return None
    return j


def ends(l):
    """Whether a log line ends the message before it."""
    return bool(MESSAGE.match(l) or AXIOMS.match(l) or THEOREMS.match(l) or DEPRECATED.match(l)
                or l.startswith('== ')
                or TIMING.search(l) or EXITED.match(l) or SIGNAL.match(l))


def read(logs):
    out = outcomes()
    rows = source_rows(declared(), LEAN)
    names = {ident(r['function']): r['function'] for r in rows}
    lasts = seconds(rows)
    for log in logs:
        lines = open(log).read().split('\n')
        module = next((l[3:].strip() for l in lines if l.startswith('== ')), None)
        if module is None:
            sys.exit(f'corpus.py: {log}: no `== <module>` line')
        mpath = os.path.join(ROOT, *module.split('.')) + '.lean'
        src = open(mpath).read().split('\n')
        timing = next((l.split(' wall ')[1] for l in lines if TIMING.search(l)), None)
        status = next((m.group(1) for m in map(EXITED.match, lines) if m), None)
        signal = next((m.group(1) for m in map(SIGNAL.match, lines) if m), None)
        axioms, failed, errors, seen, diagnostics = [], set(), set(), {}, []
        i = 0
        while i < len(lines):
            if AXIOMS.match(lines[i]):
                axioms.append(lines[i])
                i += 1
                continue
            t = THEOREMS.match(lines[i])
            if t:
                # the log of the theorems module (an info, printed without a position)
                out.setdefault('@' + t.group(1), {})[at('theorems')] = t.group(2)
                i += 1
                continue
            d = DEPRECATED.match(lines[i])
            if d:
                # the log of the deprecation module (an info, printed without a position)
                out.setdefault(d.group(1), {})[at('deprecated')] = d.group(2).strip()
                i += 1
                continue
            m = MESSAGE.match(lines[i])
            if not m:
                i += 1
                continue
            path, line, sev, first = m.group(1), int(m.group(2)), m.group(4), m.group(5)
            body = [first]
            i += 1
            while i < len(lines) and not ends(lines[i]):
                body.append(lines[i])
                i += 1
            msg = f"{sev}: {chr(10).join(body).rstrip()}"
            k = command(src, line, body[0]) if own(path, mpath) else None
            if k is None:
                # a message of no command (an import error, a message of another file): kept
                diagnostics.append((sev, f'{where(path)}:{line}:{m.group(3)}: {msg}'))
                continue
            if sev == 'warning':
                continue
            errors.add(k)
            if src[k].startswith('certilean '):
                fn, kind = src[k].split()[1], 'certify'
                failed.add(k)
            else:
                fn = re.match(CALL, src[k + 1].strip()).group(1)
                kind = 'probe' if '(row := probe)' in src[k + 3] else \
                    'last' if src[k].split()[1] in lasts else 'witness'
            fn = names.get(fn, fn)
            # the messages of one command in one log, in order, replace the earlier ones
            msgs = seen.setdefault((fn, kind), [])
            if msg not in msgs:
                msgs.append(msg)
        for (fn, kind), msgs in seen.items():
            out.setdefault(fn, {})[at(kind)] = '\n'.join(msgs)
        # how the elaboration ended: stopped (no time line: the time limit of the check), killed
        # by a signal (the memory limit), exited with a status, or completed
        if timing is None:
            ended = f'stopped before its end, at the time limit of the check ({TIMEOUT} s)'
        elif signal is not None:
            ended = f'killed by signal {signal} after {timing}'
        else:
            ended = None
        failure = None if status is None else f'exit status {status}'
        if any(sev == 'error' for sev, _ in diagnostics):
            failure = (failure + ', ' if failure else '') + 'errors outside its commands'
        if not module.startswith('Probe.'):
            # a corpus module: a `computes_witness` without a message elaborated only when the
            # check completed with status 0 and the module has no error of its own; a guarded one
            # then gave the message of the baseline, its outcome at another version
            for k, l in enumerate(src):
                if l.startswith('computes_witness ') and k not in errors:
                    fn = re.match(CALL, src[k + 1].strip()).group(1)
                    rec = out.setdefault(names.get(fn, fn), {})
                    kind = 'last' if l.split()[1] in lasts else 'witness'
                    done = 'ok'
                    if src[k - 1] == '#guard_msgs in':
                        if at(kind) == kind or kind not in rec:
                            continue
                        done = rec[kind]
                    rec[at(kind)] = f'killed: {ended}' if ended else \
                        f'unconfirmed: its corpus module failed ({failure})' if failure else done
            out.setdefault('@' + module, {})[at('elaboration')] = (timing or 'not finished') + \
                (f', {ended}' if signal is not None else ', killed' if ended else '') + \
                (f', {failure}' if failure else '')
        rec = out.setdefault('@' + module, {})
        rec.pop(at('diagnostics'), None)
        if diagnostics:
            rec[at('diagnostics')] = '\n'.join(t for _, t in diagnostics)
        # `#assert_axioms` reports carry no position: the k-th one is of the k-th `certilean`
        # without an error of the module
        if axioms:
            ok = [k for k, l in enumerate(src) if l.startswith('certilean ') and k not in failed]
            if len(ok) != len(axioms):
                sys.exit(f'corpus.py: {log}: {len(axioms)} axiom reports for {len(ok)} commands')
            for k, a in zip(ok, axioms):
                fn = src[k].split()[1]
                out.setdefault(names.get(fn, fn), {})[at('certify')] = 'info: ' + a
    write_outcomes(out)


def plan():
    """The declared rows with their phases, and the corpus modules: (name, chunk, other rows)."""
    rows = declared()
    out = outcomes()
    certified, instances = existing()
    vs = MEASURED
    for r in rows:
        # the modules follow the phases at the baseline; the table reports those of each version
        r['phases'] = {v: phase(r, out, certified, instances, v) for v in vs if v not in r['absent']}
        r['phase'], r['message'] = r['phases'][vs[0]]
        r['lasts'] = {v: last_phase(r, out, v) for v in r['phases']}
        # the call of the row: the one of the existing instance, else the one of the list
        r['call'] = instances[r['function']][1] if r['phase'] == 'existing' else call(r)
        r['witness'] = out.get(r['function'], {}).get('witness')
    modules = []
    for g, rs in groups(rows).items():
        given = {r['limit'] for r in rs if r.get('limit')}
        if len(given) > 1:
            sys.exit(f'corpus.py: the group {g} has the limits {sorted(given)}')
        limit = int(given.pop()) if given else PER_MODULE
        chunks, cur, n = [], [], 0
        for r in rs:
            if r['phase'] in ('existing', 'K', 'unknown'):
                continue
            if cur and (r['phase'] in ('accepted', 'pending') and n == limit
                        or partition(r) != partition(cur[-1])):
                chunks.append(cur)
                cur, n = [], 0
            cur.append(r)
            n += r['phase'] in ('accepted', 'pending')
        if cur:
            chunks.append(cur)
        for j, chunk in enumerate(chunks):
            modules.append((PREFIX + g + (str(j + 1) if len(chunks) > 1 else ''), chunk,
                            rs if j == 0 else []))
    settle(rows, modules)
    return rows, out, certified, modules


def settle(rows, modules):
    """At each Lean version after the baseline, each witness of a row (`witness`, and `last`, its
    second) that no corpus module kept there writes (`emits`) and whose outcomes there give
    `accepted` or `pending` is `untested` there, its message naming its phase at the baseline: a
    witness of a row `K` or `unknown` at the baseline (left out of the modules), of a row of a
    module left out there, or a second witness that its module leaves out."""
    base, *later = MEASURED
    for v in later:
        checked = {(r['function'], kind) for _, chunk, _ in at_version(modules, v) for r in chunk
                   for kind in emits(r)}
        for r in rows:
            for kind, ps in (('witness', r['phases']), ('last', r.get('lasts', {}))):
                if (r['function'], kind) not in checked and \
                        (ps.get(v) or ('',))[0] in ('accepted', 'pending'):
                    ps[v] = ('untested', untested(v, *ps[base]))


def untested(v, p, msg):
    """The message of a row whose witness no corpus module checks at the Lean version `v`, whose
    phase at the baseline is `p` with the message `msg`."""
    first = msg.split('\n')[0][:120]
    return f'no corpus module kept at Lean {v} checks its witness; at Lean {BASELINE} it is {p}' + \
        (f': {first}' if first else '')


def at_version(modules, v):
    """Select the measured modules, or the surviving rows within their original modules at a new pin."""
    if v in MEASURED:
        return [m for m in modules if not any(v in left(r) for r in m[1])]
    return [(name, kept(chunk, v), kept(others, v)) for name, chunk, others in modules]


def check_rejected(rows, out, certified, v):
    """Fails when a row declared rejected at the Lean version `v` is not rejected by
    `certilean` there or not certified at the baseline, or when `certilean` rejects a
    row there (in a corpus module or not) that it certifies at the baseline and the column `rejected`
    does not name `v`."""
    base = BASELINE
    for r in rows:
        fn, o = r['function'], out.get(r['function'], {})
        a, b = o.get('certify'), o.get(at('certify', v))
        if v in r['rejected']:
            if fn in certified or a is None or a.startswith('error: ') or b is None or \
                    not b.startswith('error: '):
                sys.exit(f'corpus.py: {fn}: declared rejected at Lean {v}, but `certilean` there '
                         f'is {(b or "not recorded")[:200]!r} and at Lean {base} '
                         f'{(a or "not recorded")[:200]!r}: the column `rejected` names a version '
                         f'whose certification fails while the one at Lean {base} succeeds')
        elif fn not in certified and v not in r['absent'] and a is not None and \
                not a.startswith('error: ') and b is not None and b.startswith('error: '):
            sys.exit(f'corpus.py: {fn}: `certilean` rejects it at Lean {v} ({b[:200]!r}) and '
                     f'certifies it at Lean {base}, but the column `rejected` does not name {v}')


def compare(rows, out, certified, modules):
    """Per function of a corpus module whose `#assert_axioms` count differs between the Lean
    versions, the count at each version where it is kept; fails when the outcomes of
    `certilean` or of the probe at a version are missing or differ otherwise, when
    `computes_witness` is rejected at a version with another outcome at the baseline, or with none
    there, or when it is accepted at a version and rejected at the baseline (a witness without an
    outcome at a version is pending there), the same for its second witness (`last`), or when the
    column `rejected` disagrees with the outcomes of `certilean` (`check_rejected`)."""
    base, *later = MEASURED
    missing, counts = [], {}
    for v in later:
        check_rejected(rows, out, certified, v)
        for _, chunk, _ in at_version(modules, v):
            for r in chunk:
                fn, o = r['function'], out.get(r['function'], {})
                kinds = ([] if fn in certified else ['certify']) + \
                    (['probe'] if r['phase'] in ('W', 'accepted', 'pending') else [])
                for kind in kinds:
                    a, b = o[kind], o.get(at(kind, v))
                    if b is None:
                        missing.append(fn)
                        continue
                    ma, mb = COUNT.match(a), COUNT.match(b)
                    if kind == 'certify' and ma and mb and ma.group(2) == mb.group(2):
                        if ma.group(1) != mb.group(1):
                            counts.setdefault(fn, [(base, ma.group(1))]).append((v, mb.group(1)))
                    elif a != b:
                        beyond = ', beyond the count of `#assert_axioms`' if kind == 'certify' else ''
                        sys.exit(f'corpus.py: {fn}: the message of {kind} at Lean {v} differs from the '
                                 f'one at Lean {base}{beyond} ({a[:200]!r}, {b[:200]!r}): one module cannot '
                                 'test both')
                for kind in ('witness', 'last') if last(r) else ('witness',):
                    a, b = o.get(kind), o.get(at(kind, v))
                    what = 'computes_witness' + (' at the last constructor' if kind == 'last' else '')
                    if r['phase'] in ('W', 'accepted', 'pending') and b is not None and \
                            b.startswith('error: ') and a != b:
                        there = 'has no outcome' if a is None else f'is {a[:200]!r}'
                        sys.exit(f'corpus.py: {fn}: {what} is rejected at Lean {v} ({b[:200]!r}) '
                                 f'and its outcome at Lean {base} {there}: one module cannot test both')
                    if r['phase'] in ('W', 'accepted', 'pending') and b == 'ok' and a is not None and \
                            a.startswith('error: '):
                        sys.exit(f'corpus.py: {fn}: {what} is accepted at Lean {v} and rejected at '
                                 f'Lean {base} ({a[:200]!r}): one module cannot test both')
        if missing:
            n = len(set(missing))
            sys.exit(f'corpus.py: no outcomes at Lean {v} of {sorted(set(missing))[:6]} '
                     f"({n} {'function' if n == 1 else 'functions'}): elaborate the modules of "
                     f'`probe --lean {v}` at that version and `read --lean {v}` their logs')
    return counts


def generated_row(r, out, certified, v):
    actual = source_row(r, v)
    if 'predecessor' not in actual:
        return actual
    fn = actual['function']
    state, message = phase(actual, out, certified, {}, v)
    probe = PROBE_OK.fullmatch(message)
    certified_here = COUNT.fullmatch(out.get(fn, {}).get(at('certify', v), ''))
    if not certified_here or state not in ('pending', 'accepted') or not probe or probe[1] != actual['call']:
        sys.exit(f'corpus.py: {fn}: no successful certification and matching probe at Lean {v}')
    actual.update(phase=state, message=message, lasts={v: last_phase(actual, out, v)})
    return actual


def generate():
    rows, out, certified, modules = plan()
    counts = compare(rows, out, certified, modules)
    os.makedirs(OUTDIR, exist_ok=True)
    rec = recorded()
    fronts = []
    source_rows(rows, LEAN)
    absent = {r['function'] for r in rows if LEAN not in MEASURED and LEAN in r['absent']}
    inactive = absent | {r['function'] for r in rows if r.get(f'retired@{LEAN}')}
    unguarded = inactive - {r['function'] for _, chunk, _ in modules for r in chunk}
    if unguarded:
        sys.exit(f'corpus.py: inactive rows outside generated modules: {sorted(unguarded)}')
    for name, chunk, others in modules:
        removed = [r for r in chunk if r['function'] in absent]
        chunk = [generated_row(r, out, certified, LEAN) for r in chunk if r['function'] not in inactive]
        if not chunk:
            sys.exit(f'corpus.py: no surviving row in {name}; retire its importers explicitly')
        write_module(name, chunk, [r for r in others if r['function'] not in inactive],
                     certified, out, counts, removed)
        if write_front(name, chunk):
            fronts.append(name)
        for r in chunk:
            for mod, imp in rec.get(r['function'], []) if r['function'] not in certified else []:
                if name not in imp:
                    print(f"corpus.py: {mod} adds the recording of {r['function']} by `certilean_record`, "
                          f'which clashes with the one of CertiLeanAsm.Witness.Corpus.{name}: import that '
                          'module there instead', file=sys.stderr)
    write_table(rows, out, modules, counts)
    print(' '.join('CertiLeanAsm.Witness.Corpus.' + m[0] for m in modules))
    print(' '.join('CertiLeanAsm.FrontEnd.Witness.Corpus.' + m for m in fronts))


def theorems():
    modules = ['CertiLeanAsm.Witness.Corpus.' + m[0] for m in at_version(plan()[3], LEAN)]
    text = [f'-- Generated by scripts/corpus.py theorems from {rel(DECLARED)}; a scratch module.'] + [
        f'import {m}' for m in modules] + ['', '/-! The public theorems of the corpus modules. -/', '',
        'open Lean Elab Command in',
        '/-- Logs, per module, the public theorems that it adds. -/',
        'elab "#corpus_theorems " ms:ident* : command => do',
        '  let env ← getEnv',
        '  for m in ms do',
        '    let some i := env.getModuleIdx? m.getId | throwError "no module {m.getId}"',
        '    let names := env.constants.map₁.toList.filterMap fun (n, c) =>',
        '      if env.getModuleIdxFor? n == some i && c matches .thmInfo _ && !n.isInternalDetail',
        '        && !isPrivateName n then some n.toString else none',
        '    logInfo m!"theorems of {m.getId}: {" ".intercalate names.mergeSort}"',
        '', '#corpus_theorems ' + ' '.join(modules), '']
    print(write_scratch(PREFIX + 'Theorems', '\n'.join(text)))


def deprecated():
    rows = kept(source_rows(declared(), LEAN), LEAN)
    mods = sorted(m for m in {source_module(r) for r in rows} if not m.startswith('Init'))
    text = [f'-- Generated by scripts/corpus.py deprecated from {rel(DECLARED)}; a scratch module.',
            'import Lean.Elab.Command', 'import Lean.Linter.Deprecated', 'import CertiLeanAsm.Words'] + [
            f'import {m}' for m in mods] + [
        '', '/-! The deprecated constants of the calls of the declared list. -/', '',
        'set_option linter.deprecated false', '',
        'open Lean Elab Command in',
        '/-- Logs the constants of the call `g a₁ … aₖ` of the function `f` that are `@[deprecated]`, or',
        'that the call does not elaborate; `g` is resolved as `certilean` resolves it',
        '(`CertiLean.Tactic.resolveConst`: a global constant, or a `private` one of one imported',
        'module). -/',
        'elab "#corpus_deprecated " f:str g:ident as:term:max* : command => do',
        '  let used ← try liftTermElabM <| Term.withoutErrToSorry do',
        '      let c : Term := mkCIdent (← CertiLean.Tactic.resolveConst g)',
        '      let e ← Term.elabTerm (← if as.isEmpty then pure c else `($c $as*)) none',
        '      Term.synthesizeSyntheticMVarsNoPostponing',
        '      pure (some (← instantiateMVars e).getUsedConstants.toList)',
        '    catch _ => pure none',
        '  let env ← getEnv',
        '  match used with',
        '  | some used =>',
        '    let names := (used.filter (Linter.isDeprecated env ·)).map toString',
        '    logInfo m!"deprecated of {f.getString}: {" ".intercalate names.eraseDups}"',
        '  | none => logInfo m!"deprecated of {f.getString} unknown: the call does not elaborate"', '']
    for r in rows:
        text.append(f"#corpus_deprecated \"{r['function']}\" {call(r)}")
    print(write_scratch(PREFIX + 'Deprecated', '\n'.join(text) + '\n'))


def targets():
    _, out, _, modules = plan()
    modules = at_version(modules, LEAN)
    names = []
    for m in modules:
        full = 'CertiLeanAsm.Witness.Corpus.' + m[0]
        t = out.get('@' + full, {}).get(at('theorems'))
        if t is None:
            sys.exit(f'corpus.py: no theorems of {full} at Lean {LEAN}: elaborate the module of '
                     f'`theorems --lean {LEAN}` there, `read --lean {LEAN}` its log')
        names += t.split()
    print('\n'.join([f'import CertiLeanAsm.Witness.Corpus.{m[0]}' for m in modules] + [''] +
                    [f'#print axioms {n}' for n in names]))


def excluded(v):
    v = version(v)
    rows, out, certified, modules = plan()
    check_rejected(rows, out, certified, v)
    if v not in MEASURED and v == toolchain():
        return
    for r in rows:
        if v in left(r) and r['phase'] == 'existing':
            sys.exit(f"corpus.py: {r['function']} is absent or rejected at Lean {v} but certified in "
                     f"{certified[r['function']]}, which this script does not write")
    paths, fronts = [], []
    for name, chunk, _ in modules:
        gone = [r['function'] for r in chunk if v in left(r)]
        if gone and len(gone) < len(chunk):
            sys.exit(f'corpus.py: the module {name} mixes rows absent or rejected at Lean {v} ({gone}) '
                     'and kept rows')
        path = os.path.join('CertiLeanAsm', 'Witness', 'Corpus', name + '.lean')
        if gone and not os.path.exists(os.path.join(ROOT, path)):
            sys.exit(f'corpus.py: no module {path}: run the generator first')
        if gone:
            paths.append(path)
            # its front-end module, which imports it
            if front_instances(chunk):
                path = os.path.join('CertiLeanAsm', 'FrontEnd', 'Witness', 'Corpus', name + '.lean')
                if not os.path.exists(os.path.join(ROOT, path)):
                    sys.exit(f'corpus.py: no module {path}: run the generator first')
                fronts.append(path)
    if paths:
        print('\n'.join(paths + fronts + importers(paths + fronts)))


def header_imports(text):
    """The modules that the header of the Lean source `text` imports: the `import` commands (with
    `public`, `meta` or `all`) after `module` or `prelude`, up to the first other command, comments
    skipped."""
    words = re.sub(r'--[^\n]*', ' ', re.sub(r'/-.*?-/', ' ', text, flags=re.S)).split()
    out, i = [], 0
    while i < len(words) and words[i] in ('module', 'prelude', 'public', 'meta', 'import'):
        if words[i] == 'import':
            i += 1 + (i + 1 < len(words) and words[i + 1] == 'all')
            if i < len(words):
                out.append(words[i])
        i += 1
    return out


def importers(paths):
    """The modules of the package under CertiLeanAsm/ and legacy CertiLean/ outside `paths` (files relative to the package
    root) that import a module of `paths`, directly or through such a module, sorted: none of them
    builds without the modules of `paths`."""
    def module(path):
        return path[:-len('.lean')].replace(os.sep, '.')
    graph = {}
    # Include importers in the old source tree during a package migration.
    trees = (os.walk(os.path.join(ROOT, name)) for name in ('CertiLeanAsm', 'CertiLean'))
    for d, _, files in itertools.chain.from_iterable(trees):
        for f in files:
            if f.endswith('.lean'):
                path = rel(os.path.join(d, f))
                with open(os.path.join(ROOT, path)) as h:
                    graph[path] = set(header_imports(h.read()))
    gone = {module(p) for p in paths}
    out = set()
    while True:
        new = {p for p, im in graph.items() if p not in out and module(p) not in gone and im & gone}
        if not new:
            # Sort by the module path within each library, independent of its prefix.
            return sorted(out, key=lambda p: (p.partition(os.sep)[2], p))
        out |= new
        gone |= {module(p) for p in new}


def doc_module(title, chunk, others, certified):
    mods = sorted({source_module(r) for r in chunk})
    acc = [r for r in chunk if r['phase'] in ('accepted', 'pending')]
    rej = [r for r in chunk if r['phase'] in ('R', 'W')]
    ns = NAMESPACE.split('.')[-1]
    two = [r for r in acc if second(r)]
    if all(not r['types'] and not r.get('arguments') and not r.get('leading') for r in chunk):
        adds = ('`recordImported` checks against its module, as the theorems of its route state; then '
                '`computes_witness` (`CertiLeanAsm.Entry`) adds at the constant every premise of the theorem '
                'of the result row, each checked by the kernel, `computes`, and `every`, its statement '
                'with the compile equation a premise.')
    else:
        adds = ('`recordImported` checks against its module, for all its arguments as the theorems of its '
                'route state; then `computes_witness` (`CertiLeanAsm.Entry`) adds at one argument tuple, '
                'chosen by type from the table of the script, every premise of the theorem of the result '
                'row, each checked by the kernel, `computes`, and `every`, its statement at every argument '
                'tuple with the compile equation a premise at each' +
                (f'; a function of one enumeration argument has a second instance `{ns}.<f>.last` at '
                 'the last constructor of the enumeration.' if two else '.'))
    d = [f'# The corpus: {title}', '',
         f"Functions of {', '.join('`' + m + '`' for m in mods)}, generated by `scripts/corpus.py` "
         f'from the declared list `{rel(DECLARED)}`. Each function' +
         (', but the rejected ones listed at the end,' if rej else '') + ' is '
         'certified by `certilean` from the recording that ' + adds]
    for r in chunk:
        if 'predecessor' in r:
            d += ['', f"At Lean {r['pin']}, `{r['function']}` is the {r['relation']} of the historical "
                  f"`{r['predecessor']}`. The witness calls the current function."]
        if r.get('leading'):
            d += ['', f"At Lean {LEAN}, the examples for `{ident(r['function'])}` supply the new "
                  f"leading argument `{r['leading']}`. This fixes the example, not the domain of `every`."]
    gone = tuple(v for v in chunk[0]['absent'] if v in MEASURED) if chunk else ()
    if gone:
        one = len(chunk) == 1
        d += ['', f'Not in {lean(gone)}: ' + ', '.join(f"`{r['function']}`" for r in chunk) +
              (' is' if one else ' are') + ' not declared there, so this module is left out of the '
              f"package at {'that version' if len(gone) == 1 else 'those versions'}."]
    no = chunk[0]['rejected'] if chunk else ()
    if no:
        d += ['', f'Rejected at {lean(no)}: `certilean` rejects ' +
              (f"`{chunk[0]['function']}`" if len(chunk) == 1 else 'each function of this module') +
              f" there (the table of the declared list gives the message), so this module is left out "
              f"of the package at {'that version' if len(no) == 1 else 'those versions'}."]
    if acc:
        # the word at `Nat` is named in the modules with a row `nat` only
        nat = ('`(taggedWord c).toUInt32` at `Nat`, the low 32 bits of the tagged word `2 * c + 1`, '
               'which determine `c` modulo `2 ^ 31` only, '
               if any(row_of(r['message']) == 'nat' for r in acc) else '')
        d += ['', f'`{ns}.<f>.computes` (one example each' +
              (f', and `{ns}.<f>.last.computes` a second one' if two else '') +
              '): at every external-call model, the only '
              'behaviour of the x86-64 assembly `tp` that CompCert4Lean compiles from the entry '
              '`certilean_entry` calling the function at the arguments is to terminate with the '
              'empty trace and `Translate.int32 (word% c)`, at the call `c`: the 32-bit word that '
              'the type of the call gives (`c.toUInt8.toUInt32` at `Bool`, `c.ctorIdx.toUInt8.toUInt32` '
              'at an enumeration, `c.toUInt32` at `UInt8`, `UInt16` and, the low 32 bits, at `UInt64` '
              f'and `USize`, `c` at `UInt32`, `c.val` at `Char`, {nat}the word of the field at a '
              'structure with one field such as `Int8`):']
        for r in acc:
            d.append(f"- `{ns}.{r['short']}.computes`: `{r['call']}`, the row `.{row_of(r['message'])}`;")
            if second(r):
                d.append(f"- `{ns}.{r['short']}.last.computes`: `{last(r)}`, the row "
                         f"`.{row_of(r['message'])}`;")
        d[-1] = d[-1][:-1] + '.'
    if rej:
        d += ['', 'Each rejection is kept as a test of its exact message:']
        for r in rej:
            who = '`certilean`' if r['phase'] == 'R' else '`computes_witness`'
            d.append(f"- `{ident(r['function'])}`: {who} rejects it ({r['phase']});")
        d[-1] = d[-1][:-1] + '.'
    old = [r for r in others if r['phase'] == 'existing' and certified[r['function']] == 'CertiLeanAsm.Certify']
    if old:
        d += ['', 'Certified in `CertiLeanAsm.Certify`, with a `computes` instance in another module, so '
              'not here: ' + ', '.join(f"`{r['function']}` (`{r['message']}`)" for r in old) + '.']
    own = [r for r in others if r['phase'] == 'existing' and r not in old]
    if own:
        d += ['', 'Certified, with a `computes` instance, in another module, so not here: ' + ', '.join(
              f"`{r['function']}` (" + (f"`{r['message']}`" if certified[r['function']] == r['message']
                                        else f"certified in `{certified[r['function']]}`, the instance in "
                                             f"`{r['message']}`") + ')' for r in own) + '.']
    stopped = [r for r in others if r['phase'] == 'K' and r['message'].startswith('not finished: ')]
    if stopped:
        d += ['', 'Kept out, not finished: the check of their corpus module was stopped at its time or '
              'memory limit before the end (the table of the declared list): ' +
              ', '.join(f"`{r['function']}`" for r in stopped) + '.']
    kern = [r for r in others if r['phase'] == 'K' and r not in stopped]
    if kern:
        d += ['', 'Kept out, `computes_witness` fails after its checks of the row, at a kernel check of '
              'a premise or another error (the table of the declared list gives the message): ' +
              ', '.join(f"`{r['function']}`" for r in kern) + '.']
    return '/-!\n' + '\n'.join(wrap(d)) + '\n-/'


def scoped(r, lines):
    """The commands `lines` of the row `r`, inside a section that sets `maxHeartbeats` to the row's
    `heartbeats` when it gives one."""
    if not r.get('heartbeats'):
        return lines
    return ['section', f"set_option maxHeartbeats {r['heartbeats']}", ''] + lines + ['end', '']


def pin_message(fn, outcomes, v):
    """An observed certification outside the published comparison, checked against its baseline."""
    if v in (BASELINE, *BUILT):
        return None
    message = outcomes.get(at('certify', v))
    if message is None or message == outcomes['certify']:
        return message
    old, new = COUNT.fullmatch(outcomes['certify']), COUNT.fullmatch(message)
    if not old or not new or old[2] != new[2]:
        sys.exit(f'corpus.py: {fn}: the certification at Lean {v} differs beyond the axiom count')
    return message


def write_module(name, chunk, others, certified, out, counts, removed=()):
    # the deprecation records of the rows at every version where they are kept
    vs = [(r, v) for r in chunk if r['phase'] != 'R'
          for v in ([r['pin']] if 'pin' in r else MEASURED) if v not in left(r)]
    unchecked = [(r['function'], v) for r, v in vs if at('deprecated', v) not in out.get(r['function'], {})]
    if unchecked:
        sys.exit(f'corpus.py: no deprecation record of {unchecked}: elaborate the module of '
                 '`deprecated --lean V` at each version V, `read --lean V` its log')
    dep = sorted({n for r, v in vs for n in out[r['function']][at('deprecated', v)].split()})
    off = [f"-- the calls name the deprecated {', '.join(f'`{n}`' for n in dep)}",
           'set_option linter.deprecated false', ''] if dep else []
    required = imports(chunk)
    for mod in sorted({source_module(r) for r in removed}):
        if f'import {mod}' not in required:
            required.append(f'import {mod}')
    text = [header()] + required + ['', doc_module(name, chunk, others, certified), ''] + off + [
        'open CertiLean.EmitC', '']
    for r in removed:
        fn = r['function']
        text += ['open Lean in', 'run_cmd do', f'  if (← getEnv).contains `{fn} then',
                 f'    throwError "{fn} is still declared; restore its corpus witness"', '']
    for r in chunk:
        fn = r['function']
        row = []
        active = pin_message(fn, out[fn], LEAN) if fn not in certified and 'pin' not in r else None
        if fn in counts and active is None:
            note = ('`#assert_axioms` reports ' +
                    ' and '.join(f'`checked {n}` at Lean {v}' for v, n in counts[fn]) +
                    ': the guard drops the infos and fails on any error or warning')
            row += ['-- ' + l for l in textwrap.wrap(note, WIDTH - 3)] + [
                DROP, f'certilean {ident(fn)}', '']
        elif fn not in certified:
            message = active if active is not None else out[fn][at('certify', r.get('pin', BASELINE))]
            kind, msg = message.split(': ', 1)
            row += [guard(kind, msg), '#guard_msgs in', f'certilean {ident(fn)}', '']
        if 'witness' in emits(r):
            row += ([guard('error', r['message']), '#guard_msgs in'] if r['phase'] == 'W' else []) + \
                [witness(r), '']
        if 'last' in emits(r):
            row += [witness(r, second=True), '']
        text += scoped(r, row)
    open(os.path.join(OUTDIR, name + '.lean'), 'w').write('\n'.join(text))


def front_instances(chunk):
    """The `computes` instances that the corpus module of the rows `chunk` adds, in its order: per
    row, the namespace under `NAMESPACE` and the call of its witness when the module writes it and
    the witness adds `computes` (accepted or pending, or guarded with an error of `every`, which
    comes after `computes`), then those of its second witness (`last`) when the module writes it."""
    out = []
    for r in chunk:
        if 'witness' in emits(r) and (r['phase'] != 'W' or
                                       r['message'].startswith('computes_witness: `every`:')):
            out.append((r['short'], r['call']))
        if 'last' in emits(r):
            out.append((r['short'] + '.last', last(r)))
    return out


def write_front(name, chunk):
    """Writes the front-end module of the corpus module `name` of the rows `chunk`,
    CertiLeanAsm/FrontEnd/Witness/Corpus/<name>.lean: one `front_end_computes` per `computes` instance
    of the corpus module (`front_instances`), in its order; nothing for a module without one. Returns
    whether it wrote the module."""
    adds = front_instances(chunk)
    if not adds:
        return False
    ns = NAMESPACE.split('.')[-1]
    d = [f'# The corpus from CompCert C: {name}', '',
         f'`front_end_computes` (`CertiLeanAsm.FrontEnd.Corpus`) at each `computes` instance of '
         f'`CertiLeanAsm.Witness.Corpus.{name}`, generated by `scripts/corpus.py` with that module from the '
         f'declared list `{rel(DECLARED)}`: in the namespace of the instance, the premises of '
         '`FrontEnd.computesAt` at the CompCert C program of the C unit that Lean\'s emitter prints for '
         'the recording, each checked by the kernel (`front_end_checks`), and `computesC`, the statement '
         'of its `computes` proved with CompCert\'s C compiler (`transf_c_program`) as the compile '
         'premise. '
         'Each instance covers one program, the entry that calls the function at the arguments:']
    d += [f'- `{ns}.{n}.computesC`: `{c}`;' for n, c in adds]
    d[-1] = d[-1][:-1] + '.'
    text = [header(), 'import CertiLeanAsm.FrontEnd.Corpus', f'import CertiLeanAsm.Witness.Corpus.{name}', '',
            '/-!\n' + '\n'.join(wrap(d)) + '\n-/', ''] + \
        [f'front_end_computes {NAMESPACE}.{n}\n' for n, _ in adds]
    os.makedirs(FRONTDIR, exist_ok=True)
    open(os.path.join(FRONTDIR, name + '.lean'), 'w').write('\n'.join(text))
    return True


def reason(r):
    lp = r.get('lasts', {}).get(BASELINE)
    if r['phase'] in ('accepted', 'pending') and lp and lp[0] in ('K', 'W'):
        first = lp[1].split('\n')[0][:120].replace('|', '\\|')
        return reason(dict(r, lasts={})) + f'; at the last constructor {lp[0]}: {first}'
    if r['phase'] == 'accepted':
        return f"`{NAMESPACE.split('.')[-1]}.{r['short']}.computes`, row `.{row_of(r['message'])}`"
    if r['phase'] == 'pending':
        w = r['witness'] or ''
        return f"row `.{row_of(r['message'])}`, " + (
            'not confirmed: ' + w[len('unconfirmed: '):] if w.startswith('unconfirmed: ') else
            'its corpus module not elaborated yet')
    if r['phase'] == 'existing':
        return f"instance in `{r['message']}`"
    if r['phase'] == 'unknown':
        return 'not run'
    first = r['message'].split('\n')[0]
    return first[:160].replace('|', '\\|')


def write_table(rows, out, modules, counts):
    def holds(rs, v):
        return sum(r['phases'][v][0] in ('accepted', 'existing') for r in rs)

    def counted(rs, v):
        by = groups([dict(r, group=r['source']) for r in rs])
        return f'at {holds(rs, v)} of {len(rs)} declared functions (' + ', '.join(
            f'{holds(s, v)} of the {len(s)} of source `{k}`' for k, s in by.items()) + ')'

    def twice(rs, v):
        """The rows whose arguments are one enumeration (`last`) with both witnesses accepted at `v`."""
        two = [r for r in rs if last(r)]
        n = sum(r['phases'][v][0] == 'accepted' and (r['lasts'].get(v) or ('',))[0] == 'accepted'
                for r in two)
        return n, len(two)

    def cell(r, v):
        """The phase of the second witness of the row `r` at `v`; empty without one."""
        if not last(r) or r['phases'].get(v, ('',))[0] not in ('accepted', 'pending'):
            return ''
        return (r['lasts'].get(v) or ('',))[0]

    def phases(rs, v):
        counts = {}
        for r in rs:
            counts[r['phases'][v][0]] = counts.get(r['phases'][v][0], 0) + 1
        return ', '.join(f'{k} {n}' for k, n in sorted(counts.items()))
    base, *later = MEASURED
    where = {r['function']: name for name, chunk, _ in modules for r in chunk}
    t = [f'# The corpus of `{rel(DECLARED)}`', ''] + description() + ['',
         f'Generated by `scripts/corpus.py` from `{rel(DECLARED)}` (the declared list) and '
         f'`{rel(OUT)}` (the messages of the elaboration); do not edit by hand.', '',
         f'This table reports the saved comparison for {lean(MEASURED)}. A newer package '
         'pin does not count as a new measurement.', '',
         f'At Lean {base}, the measured baseline, with every declared row: `computes` holds '
         f'{counted(rows, base)}, each at one argument tuple chosen by type (one example per function, not '
         'every argument); at the last constructor of the enumeration too (`<f>.last.computes`, a second '
         'example) at {} of the {} declared functions whose arguments are one enumeration.'.format(
             *twice(rows, base))]
    for v in later:
        rs = kept(rows, v)
        n = len(rows) - len(rs)
        rows_n = f"{n} {'row' if n == 1 else 'rows'}"
        t += ['', f'At Lean {v}, ' + (f'without the {rows_n} absent there (the column `absent`)' if n else
                                      'with every declared row') +
              f' and the phases of the outcomes recorded there (`--lean {v}`; a row whose '
              f'witness has no outcome there, or whose module did not confirm it, is pending there; '
              f'a witness that no corpus module kept there checks (of a row in none, or a second '
              f'witness that its module leaves out) and that its outcomes there would count as accepted '
              f'or pending is `untested` there, its phase at Lean {base} in the columns `phase`, '
              f'`reason` and `last`; '
              f'an `existing` row is counted from the build of the package there, which checks the '
              f'module of its instance): '
              f'`computes` holds {counted(rs, v)}; at the last constructor too at {{}} of the {{}} whose '
              'arguments are one enumeration.'.format(*twice(rs, v))]
    t += ['', '| Lean | declared | `computes` holds | at the last constructor too | phases |',
          '|---|---|---|---|---|']
    for v in [base] + later:
        rs = kept(rows, v)
        t.append(f'| {v} | {len(rs)} | {holds(rs, v)} | ' + '{} of {}'.format(*twice(rs, v)) +
                 f' | {phases(rs, v)} |')
    for v in later:
        no = [r for r in rows if v in r['rejected']]
        if no:
            # the messages, with the function and its module written `f` and `M`
            msgs = sorted({r['phases'][v][1].split(chr(10))[0].replace(r['function'], 'f')
                           .replace(source_module(r, v), 'M')[:160] for r in no})
            t += ['', f"Rejected at Lean {v} (the column `rejected`): `certilean` rejects {len(no)} "
                  f"declared {'function' if len(no) == 1 else 'functions'} there that it certifies at Lean "
                  f"{base}, so they count as `R` there and " +
                  ('their modules are' if all(r['function'] in where for r in no) else
                   f"the modules of the {sum(r['function'] in where for r in no)} of them in a module are") +
                  f" left out of the package there (`scripts/corpus.py excluded {v}` prints them), with the "
                  f"{'message' if len(msgs) == 1 else 'messages'} " +
                  ', '.join(f'`{m}`' for m in msgs) + ' (the function `f` of the module `M`).']
    for v in later:
        if not any(v in r['absent'] for r in rows):
            continue
        t += ['', f'Left out at Lean {v} (`scripts/corpus.py excluded {v}` prints their modules):']
        t += [f"- `{r['function']}` (`{source_module(r, v)}`): not declared in Lean {v}; " +
              (f"its module `CertiLeanAsm/Witness/Corpus/{where[r['function']]}.lean`"
               if r['function'] in where else 'in no corpus module') + ';'
              for r in rows if v in r['absent']]
        t[-1] = t[-1][:-1] + '.'
    for v in later:
        diff = []
        for name, chunk, _ in at_version(modules, v):
            rec = out.get('@CertiLeanAsm.Witness.Corpus.' + name, {})
            a, b = rec.get('theorems'), rec.get(at('theorems', v))
            for r in chunk:
                fn = r['function']
                c = dict(counts.get(fn, []))
                c = c if v in c else {}
                pre = fn + '.certified.'
                old, new = (None, None) if a is None or b is None else [
                    {n[len(pre):] for n in x.split() if n.startswith(pre)} for x in (a, b)]
                if not c and old == new:
                    continue
                parts = []
                if c:
                    parts.append(f'`#assert_axioms` reports `checked {c[base]}` at Lean {base} and '
                                 f'`checked {c[v]}` at Lean {v}, so its module drops the infos of that '
                                 f'command (`{DROP[:-3]}`) and fails on any error or warning')
                if old != new:
                    parts += [f"only at Lean {x}: " + ', '.join(f'`{n}`' for n in sorted(d))
                              for x, d in ((base, old - new), (v, new - old)) if d]
                diff.append(f"- `{fn}`: " + '; '.join(parts) + ';')
        if diff:
            diff[-1] = diff[-1][:-1] + '.'
            t += ['', f'Certificates that differ at Lean {v} (the theorems `<f>.certified.*` of '
                  f'`certilean`; the audit lines of each version, '
                  f'`scripts/corpus.py targets --lean {v}`, print the theorems of that version):'] + diff
    t += ['', '| function | module | call | phase | reason |' +
          ''.join(f' phase at {v} |' for v in later) + ' last |' + ''.join(f' last at {v} |' for v in later),
          '|---|---|---|---|---|' + '---|' * (2 * len(later) + 1)]
    for r in rows:
        gone = (f" (not in {lean(r['absent'])})" if r['absent'] else '') + \
            (f" (rejected at {lean(r['rejected'])})" if r['rejected'] else '')
        t.append(f"| `{r['function']}` | `{r['module']}` | `{r['call']}` | {r['phase']} | {reason(r)}{gone} |" +
                 ''.join(f" {r['phases'][v][0] if v in r['phases'] else 'absent'} |" for v in later) +
                 ''.join(f' {cell(r, v)} |' for v in [base] + later))
    diags = [(m, out['@' + m]['diagnostics']) for m in ('CertiLeanAsm.Witness.Corpus.' + n for n, _, _ in modules)
             if 'diagnostics' in out.get('@' + m, {})]
    if diags:
        t += ['', 'Messages of no command in the last elaboration of a corpus module:']
        t += [f"- `{m}`: {d.split(chr(10))[0][:160].replace('|', '/')}" for m, d in diags]
    retired = [(r['function'], field.removeprefix('retired@'), reason) for r in rows
               for field, reason in r.items() if field.startswith('retired@') and reason]
    if retired:
        t += ['', '## Assembly statement retirements', '']
        t += [f'- `{fn}` removed at {pin}: {reason}.' for fn, pin, reason in retired]
    open(TABLE, 'w').write('\n'.join(t) + '\n')


def main():
    global DECLARED, OUT, TABLE, PREFIX, NAMESPACE, TIMEOUT, LEAN
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('--list', default='scripts/corpus.tsv',
                    help='the declared list, relative to the package root')
    ap.add_argument('--prefix', default='', help='modules CertiLeanAsm/Witness/Corpus/<prefix><group>.lean')
    ap.add_argument('--namespace', default=NAMESPACE, help='the namespace of the instances')
    ap.add_argument('--timeout', type=int, default=900,
                    help='read: the time limit of the check in seconds, recorded for a stopped module')
    ap.add_argument('--lean', default=None,
                    help='read, probe, deprecated, theorems, targets: the Lean version '
                    '(default the toolchain)')
    ap.add_argument('command', nargs='?', default='generate',
                    choices=['generate', 'probe', 'deprecated', 'read', 'excluded', 'theorems', 'targets'])
    ap.add_argument('logs', nargs='*',
                    help='read: outputs of the elaboration, one module each; excluded: the Lean version')
    a = ap.parse_args()
    old_scratch()
    DECLARED = os.path.join(ROOT, a.list)
    stem = DECLARED[:-4] if DECLARED.endswith('.tsv') else DECLARED
    OUT, TABLE = stem + '.out.tsv', stem + '.md'
    PREFIX, NAMESPACE, TIMEOUT = a.prefix, a.namespace, a.timeout
    LEAN = version(a.lean) if a.lean else toolchain()
    if LEAN != toolchain() and LEAN not in MEASURED:
        sys.exit(f'corpus.py: Lean {LEAN} is neither the package pin nor a comparison version')
    if a.command == 'excluded' and len(a.logs) != 1:
        sys.exit('corpus.py: excluded takes one Lean version')
    {'generate': generate, 'probe': probe, 'deprecated': deprecated, 'read': lambda: read(a.logs),
     'excluded': lambda: excluded(a.logs[0]), 'theorems': theorems, 'targets': targets}[a.command]()


if __name__ == '__main__':
    main()
