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
             A module of a group closes where the versions of its rows change, so the rows absent
             at a version form whole modules, which `excluded` names.
The modules of the declared set at a Lean version are all corpus modules except those of the rows
absent there; at the toolchain of the package (`lean-toolchain`) every row is kept, and a list
with a row absent there is refused.
The outcome of each function, the message of each command, is kept in `<list>.out.tsv`, which
`read` fills from the output of the elaboration; the modules and the table `<list>.md` are
generated from the list and its outcomes.
The package is built at its toolchain and at each Lean version of `BUILT`, and the outcomes are
recorded per version: `read --lean V` keeps those of an elaboration at V apart (the kinds
`certify@V`, `probe@V`, ... of `<list>.out.tsv`), and `probe`, `deprecated` and `theorems` with
`--lean V` write their modules for the rows kept at V. The generator compares the outcomes of every
generated command at every version: where only the count of the `#assert_axioms` report of
`certify_imported` differs, the module drops the infos of that command (`#guard_msgs (drop info,
check all)`, which still fails on any error or warning) and a comment names each count; any other
difference (a rejection at one version only, another row of the call) is refused, as is a row
without its outcomes at a version where it is kept.

Run from the package root, with `--list <file>` (default scripts/corpus.tsv), `--prefix <P>`
(modules CertiLean/Witness/Corpus/<P><group>.lean, default empty) and `--namespace <N>` (the
namespace of the instances, default CertiLean.Corpus), and `--lean V` (the Lean version of `read`,
`probe`, `deprecated`, `theorems` and `targets`, default the toolchain of the package):
  python3 scripts/corpus.py [options] probe       write the probe modules
        CertiLean/Witness/Corpus/Probe/<P><group>.lean: `certify_imported f`, then
        `computes_witness` with the field `(row := probe)`, which stops at the row of the type of
        the call (or its rejection), before any return theorem is tried and any kernel check;
        print their module names
  python3 scripts/corpus.py [options] deprecated  write the scratch module
        CertiLean/Witness/Corpus/Probe/<P>Deprecated.lean, which logs, per declared function, the
        constants of its call (the function, resolved as `certify_imported` resolves it, and the
        terms of its arguments) that are `@[deprecated]` (`read` its log); a corpus module sets
        `linter.deprecated` to false exactly when one of its calls names one
  python3 scripts/corpus.py [options] read LOG...  read the messages of the elaboration of probe,
        deprecation or corpus modules (the output of the one-module check: its `== <module>` line,
        the messages of `lean` and the line of `/usr/bin/time`, one module per log) into the
        outcomes. A message is a command's when it lies in the text of a `certify_imported` or
        `computes_witness` command (or names its `#guard_msgs`); any other message (an import
        error, a message of another file) is kept as a diagnostic of the module. A command of a
        corpus module without a message elaborated only when `lean` exited with status 0 and the
        module has no error outside its commands; otherwise it is `unconfirmed` (still pending),
        or not finished when the check was stopped (`--timeout <s>`, default 900, the time limit
        of the check, is recorded) or killed by a signal (the memory limit)
  python3 scripts/corpus.py [options]             write the corpus modules and the table; print
        the module names, and name each module of CertiLean/Witness that adds by `record_imported`
        the recording of a function that a corpus module certifies without being imported there
        (the two recordings clash: that module imports the corpus module instead)
  python3 scripts/corpus.py [options] excluded V  print the corpus modules to leave out at the Lean
        version V (`4.36`), one file per line relative to the package root: the modules of the
        rows absent at V; fail when a module mixes rows absent at V and kept rows, or when a row
        absent at V is certified in a module that the script does not write
  python3 scripts/corpus.py [options] theorems    write the scratch module
        CertiLean/Witness/Corpus/Probe/<P>Theorems.lean, which imports the corpus modules and logs
        the public theorems that each adds (`read` its log)
  python3 scripts/corpus.py [options] targets     print the audit lines of the corpus modules: one
        `import` per module, then one `#print axioms` per public theorem that they add (the
        theorems of `certify_imported`, `f.codegen.*`, and of `computes_witness`, `<N>.<short>.*`),
        from the log of the theorems module (with `--lean V`, of its elaboration at V)

Phases: `R` (`certify_imported` rejects), `W` (`computes_witness` rejects before the kernel: in the
probe, the type of the call; in the corpus module, an error of `computes_witness`, `uncurry%` or
`returns_arguments%`, for example no return theorem taken), `K` (a kernel check of a premise
fails, or any other error of the command; or its module is stopped at the time or memory limit
of the check before its end, so not finished: kept out of the modules, recorded in the table),
`accepted` (`computes` elaborates), `existing` (certified in CertiLean/Certify.lean or in a module of
CertiLean/Witness, with a `computes` instance in a module of CertiLean/Witness, so not certified
again; the table shows the call of that instance), `pending` (the probe accepts it; its corpus
module is not elaborated yet, or its last elaboration did not confirm it), `unknown` (not probed
yet).
"""

import argparse
import os
import re
import sys
import textwrap

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OUTDIR = os.path.join(ROOT, 'CertiLean', 'Witness', 'Corpus')
PER_MODULE = 6
# set by `main` from the command line
DECLARED = OUT = TABLE = None
PREFIX = ''
NAMESPACE = 'CertiLean.Corpus'
TIMEOUT = 900
# the Lean version of `--lean` (default the toolchain of the package), set by `main`
LEAN = None
# the Lean versions other than the toolchain at which the package is built
BUILT = ('4.36',)
# the guard of a `certify_imported` whose `#assert_axioms` count differs between versions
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
    # enumerations: the first constructor
    'Ordering': 'Ordering.lt',
    'Std.Http.Protocol.H1.Direction': 'Std.Http.Protocol.H1.Direction.receiving',
    'Std.Broadcast.Error': 'Std.Broadcast.Error.closed',
    'Std.CloseableChannel.Error': 'Std.CloseableChannel.Error.closed',
    'Std.Tactic.BVDecide.BVBinOp': 'Std.Tactic.BVDecide.BVBinOp.and',
    'Std.Tactic.BVDecide.Gate': 'Std.Tactic.BVDecide.Gate.and',
    'Std.Time.Weekday': 'Std.Time.Weekday.monday',
    'Std.Time.DayPeriod': 'Std.Time.DayPeriod.am',
    'Std.Time.ExtendedDayPeriod': 'Std.Time.ExtendedDayPeriod.midnight',
}

ENTRY = '(entry := LP64ClightContext.sourceIdentifier "lean_codegen_entry")'
TEMP = '(temp := LP64ClightContext.freshIdentifier 0)'
WIDTH = 100
PROBE_OK = re.compile(r'^error: computes_witness: \(row := probe\) but the call (.*) has the row (\w+)$', re.S)
PRE_KERNEL = ('error: computes_witness:', 'error: uncurry%:', 'error: returns_arguments%:')
THEOREMS = re.compile(r'^theorems of (CertiLean\.Witness\.Corpus\.\S+): ?(.*)$')
AXIOMS = re.compile(r'^#assert_axioms: checked \d+, all within \[.*\]$')
COUNT = re.compile(r'^info: #assert_axioms: checked (\d+)(, all within \[.*\])$')
# a message of `lean`: its file (absolute, or relative to the package root), line, column
MESSAGE = re.compile(r'^(\S+\.lean):(\d+):(\d+): (error|warning|info)(?:\([^)]*\))?: ?(.*)$')
TIMING = re.compile(r' wall [\d.]+ s rss \d+ KB$')
EXITED = re.compile(r'^Command exited with non-zero status (\d+)$')
SIGNAL = re.compile(r'^Command terminated by signal (\d+)$')
DEPRECATED = re.compile(r'^deprecated of (\S+): ?(.*)$')
COMMAND = re.compile(r'(certify_imported|computes_witness) ')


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
    """The Lean version of the package (`lean-toolchain`), at which every row is kept."""
    with open(os.path.join(ROOT, 'lean-toolchain')) as f:
        m = re.search(r':v?(\d+\.\d+)', f.read())
    if not m:
        sys.exit('corpus.py: lean-toolchain names no release version')
    return m.group(1)


def versions(rows):
    """The toolchain of the package, then every version of `BUILT` and every version at which a
    row is absent."""
    base = toolchain()
    return [base] + sorted(({v for r in rows for v in r['absent']} | set(BUILT)) - {base}, key=order)


def at(kind, v=None):
    """The key of the outcome `kind` at the Lean version `v` (default `--lean`): `kind` at the
    toolchain of the package, `kind@v` at another version."""
    v = v or LEAN or toolchain()
    return kind if v == toolchain() else f'{kind}@{v}'


def kept(rows, v):
    """The rows of the declared set at the Lean version `v`: those not absent there."""
    return [r for r in rows if v not in r['absent']]


def lean(vs):
    return 'Lean ' + ' and '.join(vs)


def description():
    with open(DECLARED) as f:
        return [l[1:].strip() for l in f if l.startswith('#')]


def declared():
    with open(DECLARED) as f:
        lines = [l.rstrip('\n') for l in f if not l.startswith('#') and l.strip()]
    keys = lines[0].split('\t')
    base = toolchain()
    rows = []
    for l in lines[1:]:
        r = dict(zip(keys, l.split('\t')))
        r['types'] = [t for t in r.get('types', '').split(',') if t]
        r['short'] = r.get('short') or r['function'].split('.')[-1]
        r['source'] = r.get('source') or 'declared'
        r['absent'] = tuple(sorted({version(v) for v in r.get('absent', '').split(',') if v.strip()},
                                   key=order))
        if base in r['absent']:
            sys.exit(f"corpus.py: {r['function']}: absent at {base}, the version of the package, "
                     'where every row is kept')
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
                out.setdefault(fn, {})[kind] = '\t'.join(text).replace('\\n', '\n')
    return out


def write_outcomes(out):
    # the rows of a module are kept while its file exists (an earlier module of a split group goes)
    out = {k: v for k, v in out.items()
           if not k.startswith('@') or os.path.exists(os.path.join(ROOT, *k[1:].split('.')) + '.lean')}
    with open(OUT, 'w') as f:
        f.write('# Written by scripts/corpus.py read: per function, the message of each command\n')
        f.write('# (certify: certify_imported; witness: computes_witness; probe: computes_witness\n')
        f.write('# with (row := probe)), newlines escaped as \\n; a kind kind@V is its message at\n')
        f.write('# the Lean version V, the kind alone at the toolchain of the package.\n')
        for fn in sorted(out):
            for kind in sorted(out[fn]):
                text = out[fn][kind].replace('\n', '\\n')
                # an empty message (a module without public theorems) leaves the third column out
                f.write(f'{fn}\t{kind}' + (f'\t{text}' if text else '') + '\n')


def ident(fn):
    """The identifier of a declaration: a private name `_private.M.0.n` is written `n`."""
    m = re.match(r'_private\.(?:[^.]+\.)*?0\.(.*)$', fn)
    return m.group(1) if m else fn


def call(r):
    args = r.get('arguments') or ' '.join(ARGUMENTS[t] for t in r['types'])
    return f"{ident(r['function'])} {args}".rstrip()


def balanced(text, i):
    """The text from `i` to the parenthesis that closes at depth 0, its spaces collapsed."""
    depth, j = 0, i
    while j < len(text) and (depth > 0 or text[j] != ')'):
        depth += {'(': 1, ')': -1}.get(text[j], 0)
        j += 1
    return ' '.join(text[i:j].split())


def witness_modules():
    """The modules of CertiLean/Witness (not those of its directories), with their texts."""
    wdir = os.path.join(ROOT, 'CertiLean', 'Witness')
    return [('CertiLean.Witness.' + name[:-5], open(os.path.join(wdir, name)).read())
            for name in sorted(os.listdir(wdir)) if name.endswith('.lean')]


def existing():
    """The functions certified outside the corpus, each with the module that certifies it
    (CertiLean/Certify.lean or a module of CertiLean/Witness), and for each function the module of
    CertiLean/Witness with a `computes` instance of it and the call of that instance."""
    certified = {}
    sources = [('CertiLean.Certify', open(os.path.join(ROOT, 'CertiLean', 'Certify.lean')).read())]
    for mod, text in sources + witness_modules():
        lines = text.split('\n')
        for i, l in enumerate(lines):
            m = re.match(r'certify_imported (\S+)$', l)
            if m and i >= 2 and (lines[i - 1] == '#guard_msgs in' and lines[i - 2].startswith('/-- info:')
                                 or lines[i - 1] == DROP):
                certified.setdefault(m.group(1), mod)
    instances = {}
    for mod, text in witness_modules():
        for m in re.finditer(r'^computes_witness \S+\n\s*\(call := ', text, re.M):
            c = balanced(text, m.end())
            instances.setdefault(c.split()[0], (mod, c))
    return certified, instances


def recorded():
    """Per function, the modules of CertiLean/Witness that add its recording by `record_imported`,
    each with the corpus modules that it imports."""
    rec = {}
    for mod, text in witness_modules():
        imp = set(re.findall(r'^import CertiLean\.Witness\.Corpus\.(\S+)$', text, re.M))
        for fn in re.findall(r'^record_imported (\S+)$', text, re.M):
            rec.setdefault(fn, []).append((mod, imp))
    return rec


def phase(r, out, certified, instances):
    """The phase of the row `r`, and its message (for `accepted`, the probe's message)."""
    fn = r['function']
    o = out.get(fn, {})
    if fn in certified and fn in instances:
        return 'existing', instances[fn][0]
    if fn not in certified:
        c = o.get('certify')
        if c is None:
            return 'unknown', ''
        if c.startswith('error: '):
            return 'R', c[len('error: '):]
    p, w = o.get('probe'), o.get('witness')
    if p is None:
        return 'unknown', ''
    if not PROBE_OK.match(p):
        return 'W', p[len('error: '):]
    if w is None:
        return 'pending', p
    if w.startswith(PRE_KERNEL):
        return 'W', w[len('error: '):]
    if w.startswith('unconfirmed: '):
        return 'pending', p
    if w.startswith('killed: '):
        return 'K', 'not finished: its corpus module was ' + w[len('killed: '):]
    if w != 'ok':
        return 'K', w[len('error: '):] if w.startswith('error: ') else w
    return 'accepted', p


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
    mods = sorted({r['module'] for r in rows if not r['module'].startswith('Init')})
    return ['import CertiLean.Certify', 'import CertiLean.Entry'] + [f'import {m}' for m in mods]


def witness(r, extra=''):
    return '\n'.join([f"computes_witness {NAMESPACE}.{r['short']}",
                      f"  (call := {call(r)})", f"  {ENTRY}", f"  {TEMP}" + extra])


def header():
    return (f'-- Generated by scripts/corpus.py from {rel(DECLARED)} and {rel(OUT)}; '
            'do not edit by hand.')


def groups(rows):
    gs = {}
    for r in rows:
        gs.setdefault(r['group'], []).append(r)
    return gs


def probe():
    rows = kept(declared(), LEAN)
    certified, instances = existing()
    pdir = os.path.join(OUTDIR, 'Probe')
    os.makedirs(pdir, exist_ok=True)
    names = []
    for g, rs in groups([r for r in rows
                         if not (r['function'] in certified and r['function'] in instances)]).items():
        for k in range(0, len(rs), 8):
            chunk = rs[k:k + 8]
            name = PREFIX + g + (str(k // 8 + 1) if len(rs) > 8 else '')
            text = [header()] + imports(chunk) + [
                '', '/-! A probe of the corpus: certification, and the row of `computes_witness`. -/', '',
                'open LeanCodegen.EmitC', '']
            for r in chunk:
                if r['function'] not in certified:
                    text += [f"certify_imported {ident(r['function'])}", '']
                text += [witness(r, ' (row := probe)'), '']
            open(os.path.join(pdir, name + '.lean'), 'w').write('\n'.join(text))
            names.append('CertiLean.Witness.Corpus.Probe.' + name)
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
    names = {ident(r['function']): r['function'] for r in declared()}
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
            if src[k].startswith('certify_imported '):
                fn, kind = src[k].split()[1], 'certify'
                failed.add(k)
            else:
                fn = re.match(r'\(call := ([^\s)]+)', src[k + 1].strip()).group(1)
                kind = 'probe' if '(row := probe)' in src[k + 3] else 'witness'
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
        if '.Probe.' not in module:
            # a corpus module: a `computes_witness` without a message elaborated only when the
            # check completed with status 0 and the module has no error of its own
            for k, l in enumerate(src):
                if l.startswith('computes_witness ') and k not in errors and src[k - 1] != '#guard_msgs in':
                    fn = re.match(r'\(call := ([^\s)]+)', src[k + 1].strip()).group(1)
                    out.setdefault(names.get(fn, fn), {})[at('witness')] = \
                        f'killed: {ended}' if ended else \
                        f'unconfirmed: its corpus module failed ({failure})' if failure else 'ok'
            out.setdefault('@' + module, {})[at('elaboration')] = (timing or 'not finished') + \
                (f', {ended}' if signal is not None else ', killed' if ended else '') + \
                (f', {failure}' if failure else '')
        rec = out.setdefault('@' + module, {})
        rec.pop(at('diagnostics'), None)
        if diagnostics:
            rec[at('diagnostics')] = '\n'.join(t for _, t in diagnostics)
        # `#assert_axioms` reports carry no position: the k-th one is of the k-th `certify_imported`
        # without an error of the module
        if axioms:
            ok = [k for k, l in enumerate(src) if l.startswith('certify_imported ') and k not in failed]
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
    for r in rows:
        r['phase'], r['message'] = phase(r, out, certified, instances)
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
                        or r['absent'] != cur[-1]['absent']):
                chunks.append(cur)
                cur, n = [], 0
            cur.append(r)
            n += r['phase'] in ('accepted', 'pending')
        if cur:
            chunks.append(cur)
        for j, chunk in enumerate(chunks):
            modules.append((PREFIX + g + (str(j + 1) if len(chunks) > 1 else ''), chunk,
                            rs if j == 0 else []))
    return rows, out, certified, modules


def at_version(modules, v):
    """The corpus modules of the declared set at the Lean version `v`."""
    return [m for m in modules if not any(v in r['absent'] for r in m[1])]


def compare(rows, out, certified, modules):
    """Per function of a corpus module whose `#assert_axioms` count differs between the Lean
    versions, the count at each version where it is kept; fails when the outcomes of a generated
    command at a version are missing or differ otherwise."""
    base, *later = versions(rows)
    missing, counts = [], {}
    for v in later:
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
        if missing:
            n = len(set(missing))
            sys.exit(f'corpus.py: no outcomes at Lean {v} of {sorted(set(missing))[:6]} '
                     f"({n} {'function' if n == 1 else 'functions'}): elaborate the modules of "
                     f'`probe --lean {v}` at that version and `read --lean {v}` their logs')
    return counts


def generate():
    rows, out, certified, modules = plan()
    counts = compare(rows, out, certified, modules)
    os.makedirs(OUTDIR, exist_ok=True)
    rec = recorded()
    for name, chunk, others in modules:
        write_module(name, chunk, others, certified, out, counts)
        for r in chunk:
            for mod, imp in rec.get(r['function'], []) if r['function'] not in certified else []:
                if name not in imp:
                    print(f"corpus.py: {mod} adds the recording of {r['function']} by `record_imported`, "
                          f'which clashes with the one of CertiLean.Witness.Corpus.{name}: import that '
                          'module there instead', file=sys.stderr)
    write_table(rows, out, modules, counts)
    print(' '.join('CertiLean.Witness.Corpus.' + m[0] for m in modules))


def theorems():
    modules = ['CertiLean.Witness.Corpus.' + m[0] for m in at_version(plan()[3], LEAN)]
    pdir = os.path.join(OUTDIR, 'Probe')
    os.makedirs(pdir, exist_ok=True)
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
    open(os.path.join(pdir, PREFIX + 'Theorems.lean'), 'w').write('\n'.join(text))
    print(f'CertiLean.Witness.Corpus.Probe.{PREFIX}Theorems')


def deprecated():
    rows = kept(declared(), LEAN)
    mods = sorted({r['module'] for r in rows if not r['module'].startswith('Init')})
    pdir = os.path.join(OUTDIR, 'Probe')
    os.makedirs(pdir, exist_ok=True)
    text = [f'-- Generated by scripts/corpus.py deprecated from {rel(DECLARED)}; a scratch module.',
            'import Lean.Elab.Command', 'import Lean.Linter.Deprecated', 'import CertiLean.Names'] + [
            f'import {m}' for m in mods] + [
        '', '/-! The deprecated constants of the calls of the declared list. -/', '',
        'set_option linter.deprecated false', '',
        'open Lean Elab Command in',
        '/-- Logs the constants of the call `g a₁ … aₖ` of the function `f` that are `@[deprecated]`, or',
        'that the call does not elaborate; `g` is resolved as `certify_imported` resolves it',
        '(`CertiLean.resolveConst`: a global constant, or a `private` one of one imported module). -/',
        'elab "#corpus_deprecated " f:str g:ident as:term:max* : command => do',
        '  let used ← try liftTermElabM <| Term.withoutErrToSorry do',
        '      let c : Term := mkCIdent (← CertiLean.resolveConst g)',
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
    open(os.path.join(pdir, PREFIX + 'Deprecated.lean'), 'w').write('\n'.join(text) + '\n')
    print(f'CertiLean.Witness.Corpus.Probe.{PREFIX}Deprecated')


def targets():
    _, out, _, modules = plan()
    modules = at_version(modules, LEAN)
    names = []
    for m in modules:
        full = 'CertiLean.Witness.Corpus.' + m[0]
        t = out.get('@' + full, {}).get(at('theorems'))
        if t is None:
            sys.exit(f'corpus.py: no theorems of {full} at Lean {LEAN}: elaborate the module of '
                     f'`theorems --lean {LEAN}` there, `read --lean {LEAN}` its log')
        names += t.split()
    print('\n'.join([f'import CertiLean.Witness.Corpus.{m[0]}' for m in modules] + [''] +
                    [f'#print axioms {n}' for n in names]))


def excluded(v):
    v = version(v)
    rows, _, certified, modules = plan()
    for r in rows:
        if v in r['absent'] and r['phase'] == 'existing':
            sys.exit(f"corpus.py: {r['function']} is absent at Lean {v} but certified in "
                     f"{certified[r['function']]}, which this script does not write")
    paths = []
    for name, chunk, _ in modules:
        gone = [r['function'] for r in chunk if v in r['absent']]
        if gone and len(gone) < len(chunk):
            sys.exit(f'corpus.py: the module {name} mixes rows absent at Lean {v} ({gone}) and kept rows')
        path = os.path.join('CertiLean', 'Witness', 'Corpus', name + '.lean')
        if gone and not os.path.exists(os.path.join(ROOT, path)):
            sys.exit(f'corpus.py: no module {path}: run the generator first')
        if gone:
            paths.append(path)
    if paths:
        print('\n'.join(paths))


def doc_module(title, chunk, others, certified):
    mods = sorted({r['module'] for r in chunk})
    acc = [r for r in chunk if r['phase'] in ('accepted', 'pending')]
    rej = [r for r in chunk if r['phase'] in ('R', 'W')]
    ns = NAMESPACE.split('.')[-1]
    d = [f'# The corpus: {title}', '',
         f"Functions of {', '.join('`' + m + '`' for m in mods)}, generated by `scripts/corpus.py` "
         f'from the declared list `{rel(DECLARED)}`. Each function is '
         'certified by `certify_imported` (`CertiLean.Certify`) from the recording that '
         '`recordImported` checks against its module, for all its arguments as the theorems of its '
         'route state; then `computes_witness` (`CertiLean.Entry`) adds at one argument tuple, '
         'chosen by type from the table of the script, every premise of the theorem of the result '
         'row, each checked by the kernel, and `computes`.']
    gone = chunk[0]['absent'] if chunk else ()
    if gone:
        one = len(chunk) == 1
        d += ['', f'Not in {lean(gone)}: ' + ', '.join(f"`{r['function']}`" for r in chunk) +
              (' is' if one else ' are') + ' not declared there, so this module is left out of the '
              f"package at {'that version' if len(gone) == 1 else 'those versions'}."]
    if acc:
        d += ['', f'`{ns}.<f>.computes` (one example each): at every external-call model, the only '
              'behaviour of the x86-64 assembly `tp` that CompCert4Lean compiles from the entry '
              '`lean_codegen_entry` calling the function at the arguments is to terminate with the '
              'empty trace and `Translate.int32 (word% c)`, at the call `c`: the 32-bit word that '
              'the type of the call gives (`c.toUInt8.toUInt32` at `Bool`, `c.ctorIdx.toUInt8.toUInt32` '
              'at an enumeration, `c.toUInt32` at `UInt8`, `UInt16` and, the low 32 bits, at `UInt64` '
              'and `USize`, `c` at `UInt32`, `c.val` at `Char`, the word of the field at a structure '
              'with one field such as `Int8`):']
        for r in acc:
            d.append(f"- `{ns}.{r['short']}.computes`: `{r['call']}`, the row `.{row_of(r['message'])}`;")
        d[-1] = d[-1][:-1] + '.'
    if rej:
        d += ['', 'Each rejection is kept as a test of its exact message:']
        for r in rej:
            who = '`certify_imported`' if r['phase'] == 'R' else '`computes_witness`'
            d.append(f"- `{ident(r['function'])}`: {who} rejects it ({r['phase']});")
        d[-1] = d[-1][:-1] + '.'
    old = [r for r in others if r['phase'] == 'existing' and certified[r['function']] == 'CertiLean.Certify']
    if old:
        d += ['', 'Certified in `CertiLean.Certify`, with a `computes` instance in another module, so '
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


def write_module(name, chunk, others, certified, out, counts):
    # the deprecation records of the rows at every version where they are kept
    vs = [(r, v) for r in chunk if r['phase'] != 'R' for v in versions(chunk) if v not in r['absent']]
    unchecked = [(r['function'], v) for r, v in vs if at('deprecated', v) not in out.get(r['function'], {})]
    if unchecked:
        sys.exit(f'corpus.py: no deprecation record of {unchecked}: elaborate the module of '
                 '`deprecated --lean V` at each version V, `read --lean V` its log')
    dep = sorted({n for r, v in vs for n in out[r['function']][at('deprecated', v)].split()})
    off = [f"-- the calls name the deprecated {', '.join(f'`{n}`' for n in dep)}",
           'set_option linter.deprecated false', ''] if dep else []
    text = [header()] + imports(chunk) + ['', doc_module(name, chunk, others, certified), ''] + off + [
        'open LeanCodegen.EmitC', '']
    for r in chunk:
        fn = r['function']
        if fn in counts:
            note = ('`#assert_axioms` reports ' +
                    ' and '.join(f'`checked {n}` at Lean {v}' for v, n in counts[fn]) +
                    ': the guard drops the infos and fails on any error or warning')
            text += ['-- ' + l for l in textwrap.wrap(note, WIDTH - 3)] + [
                DROP, f'certify_imported {ident(fn)}', '']
        elif fn not in certified:
            kind, msg = out[fn]['certify'].split(': ', 1)
            text += [guard(kind, msg), '#guard_msgs in', f'certify_imported {ident(fn)}', '']
        if r['phase'] == 'W':
            text += [guard('error', r['message']), '#guard_msgs in', witness(r), '']
        elif r['phase'] in ('accepted', 'pending'):
            text += [witness(r), '']
    open(os.path.join(OUTDIR, name + '.lean'), 'w').write('\n'.join(text))


def reason(r):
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
    def holds(rs):
        return sum(r['phase'] in ('accepted', 'existing') for r in rs)

    def counted(rs):
        by = groups([dict(r, group=r['source']) for r in rs])
        return f'at {holds(rs)} of {len(rs)} declared functions (' + ', '.join(
            f'{holds(s)} of the {len(s)} of source `{k}`' for k, s in by.items()) + ')'

    def phases(rs):
        counts = {}
        for r in rs:
            counts[r['phase']] = counts.get(r['phase'], 0) + 1
        return ', '.join(f'{k} {n}' for k, n in sorted(counts.items()))
    base, *later = versions(rows)
    where = {r['function']: name for name, chunk, _ in modules for r in chunk}
    t = [f'# The corpus of `{rel(DECLARED)}`', ''] + description() + ['',
         f'Generated by `scripts/corpus.py` from `{rel(DECLARED)}` (the declared list) and '
         f'`{rel(OUT)}` (the messages of the elaboration); do not edit by hand.', '',
         f'At Lean {base}, the toolchain of the package, with every declared row: `computes` holds '
         f'{counted(rows)}, each at one argument tuple chosen by type (one example per function, not '
         'every argument).']
    for v in later:
        rs = kept(rows, v)
        n = len(rows) - len(rs)
        rows_n = f"{n} {'row' if n == 1 else 'rows'}"
        t += ['', f'At Lean {v}, ' + (f'without the {rows_n} absent there (the column `absent`)' if n else
                                      'with every declared row') +
              f' and the same phases (the outcomes recorded there, `--lean {v}`): '
              f'`computes` holds {counted(rs)}.']
    t += ['', '| Lean | declared | `computes` holds | phases |', '|---|---|---|---|']
    for v in [base] + later:
        rs = kept(rows, v)
        t.append(f'| {v} | {len(rs)} | {holds(rs)} | {phases(rs)} |')
    for v in later:
        if not any(v in r['absent'] for r in rows):
            continue
        t += ['', f'Left out at Lean {v} (`scripts/corpus.py excluded {v}` prints their modules):']
        t += [f"- `{r['function']}` (`{r['module']}`): not declared in Lean {v}; " +
              (f"its module `CertiLean/Witness/Corpus/{where[r['function']]}.lean`"
               if r['function'] in where else 'in no corpus module') + ';'
              for r in rows if v in r['absent']]
        t[-1] = t[-1][:-1] + '.'
    for v in later:
        diff = []
        for name, chunk, _ in at_version(modules, v):
            rec = out.get('@CertiLean.Witness.Corpus.' + name, {})
            a, b = rec.get('theorems'), rec.get(at('theorems', v))
            for r in chunk:
                fn = r['function']
                c = dict(counts.get(fn, []))
                c = c if v in c else {}
                pre = fn + '.codegen.'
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
            t += ['', f'Certificates that differ at Lean {v} (the theorems `<f>.codegen.*` of '
                  f'`certify_imported`; the audit lines of each version, '
                  f'`scripts/corpus.py targets --lean {v}`, print the theorems of that version):'] + diff
    t += ['', '| function | module | call | phase | reason |', '|---|---|---|---|---|']
    for r in rows:
        gone = f" (not in {lean(r['absent'])})" if r['absent'] else ''
        t.append(f"| `{r['function']}` | `{r['module']}` | `{r['call']}` | {r['phase']} | {reason(r)}{gone} |")
    diags = [(m, out['@' + m]['diagnostics']) for m in ('CertiLean.Witness.Corpus.' + n for n, _, _ in modules)
             if 'diagnostics' in out.get('@' + m, {})]
    if diags:
        t += ['', 'Messages of no command in the last elaboration of a corpus module:']
        t += [f"- `{m}`: {d.split(chr(10))[0][:160].replace('|', '/')}" for m, d in diags]
    open(TABLE, 'w').write('\n'.join(t) + '\n')


def main():
    global DECLARED, OUT, TABLE, PREFIX, NAMESPACE, TIMEOUT, LEAN
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('--list', default='scripts/corpus.tsv',
                    help='the declared list, relative to the package root')
    ap.add_argument('--prefix', default='', help='modules CertiLean/Witness/Corpus/<prefix><group>.lean')
    ap.add_argument('--namespace', default='CertiLean.Corpus', help='the namespace of the instances')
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
    DECLARED = os.path.join(ROOT, a.list)
    stem = DECLARED[:-4] if DECLARED.endswith('.tsv') else DECLARED
    OUT, TABLE = stem + '.out.tsv', stem + '.md'
    PREFIX, NAMESPACE, TIMEOUT = a.prefix, a.namespace, a.timeout
    LEAN = version(a.lean) if a.lean else toolchain()
    if LEAN not in versions(declared()):
        sys.exit(f'corpus.py: the package is not built at Lean {LEAN} (the toolchain, `BUILT`)')
    if a.command == 'excluded' and len(a.logs) != 1:
        sys.exit('corpus.py: excluded takes one Lean version')
    {'generate': generate, 'probe': probe, 'deprecated': deprecated, 'read': lambda: read(a.logs),
     'excluded': lambda: excluded(a.logs[0]), 'theorems': theorems, 'targets': targets}[a.command]()


if __name__ == '__main__':
    main()
