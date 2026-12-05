#!/usr/bin/env python3
# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Authors: Robert Joseph George
"""The summary of the generality measure of `certify --bridge` (measure.sh; README.md of
audit/bridge/certify, section "The generality measure"): a count by a Python script over the logs
of the certify executable, not a theorem.

  summary.py [--out CORPUS_OUT] WORK_DIR

The requested rows are the inventory: every `<work>/rows-<list>.json` that `requests.py rows`
wrote for a call of measure.sh (a batch, named by the hash `<list>` of its module list), with
its fingerprint `<work>/fingerprint/<list>`. A request is identified by its module and the full
name of its row (with a private prefix); a request that several batches name is counted once, and
only when those batches agree on the Lean sources, the certify executable, the corpus revision
and the cap and request the same rows of the module; otherwise the combination is rejected (each
such request fails and the summary exits 1). The run of a module is the one its exit record
`<work>/log/<M>.exit` (`<code> <seconds> <list>`) names, with its log `<work>/log/<M>.log`; the
point of a request is the POINT line of its row in `<work>/points-<list>.tsv` of that batch (line
k for row k, with the same module and name), and `<work>/points-<list>.exit` is the exit code of
Points.lean.

Every requested row gets one outcome. When the run of its module completed, it is `bridged` when the
log has the line `check of f at the .olean of M` (every declaration of `Bridge.add` checked by the
kernel and compared with the module's .olean, `Bridge.run`) and the run published the bridge module
(its line `wrote <module> to <path>`, printed after the transfer, the axiom audit of the written
module and `publish`, with a file at that path; at exit 0, or at exit 1 when another request of the
module was refused: `Bridge.run` publishes per request); `lean only` when it also has the line
`bridge f: not exported: ...` (proved in Lean with the low 32 bits of the result as the word, and
not exportable to the Rocq entry, which takes an `int` return type; `not_exported_class` names the
class from the C return type of the line: an `unsigned long` result, a `UInt64` or `USize`, or a
tagged `Nat` result, the word `lean_box(n)` at the pointer type `lean_object *`; an older certify
prints that line, when the Rocq `Entry` has an `int` return type field; in the current certify every
bridged request has its entry, so its log has no `lean only` row);
`checked` when it has the check line and the run published no module (exit 1 with a refusal and no
`wrote` line: the module of the bridged requests failed after their checks, in the transfer, the
axiom audit of the written module or `publish`, and the last `certify --bridge:` line says why;
an older `Bridge.run` writes no module whenever a request was refused); and `refused` with the
reason of the line `bridge f: refused: <reason>`. A run completed when certify exited with an
ordinary status of `--bridge` and printed its line `bridge summary: B bridged, R refused` with B + R
the number of requests of the run: 0 with R = 0 and the module published, or 1 with R > 0 (a
refusal), the module published or not. Otherwise the request `failed`, with the reason: the run did
not complete (no exit record, the cap, another exit code, no summary line, a summary of other
requests, exit 1 with no refusal: the bridge module was not written, exit 0 without the `wrote`
line, a `wrote` line without the file it names), the row has no POINT line (Points.lean stopped
before it) or a POINT line of another row, the row names no constant (the point `?`), the log has no
line for it, or the overlap is rejected. Each refusal is put in the first class of `CLASSES` whose
pattern matches its reason; the class says which acceptance condition of certify failed
(`bridgeRefusal?` of LeanCodegenCertify/Main.lean, `Bridge.add`, `pointOf`, `wordOf`, `reach` of
LeanCodegenCertify/Bridge.lean). The rows in the release scope of scope.py (`scope.classify` on the
corpus report) are counted apart.

Prints the fingerprints and batches, one line per module, the totals (requests, bridged, lean
only, checked, refused, failed), the refusal classes by size with one example each, the same for the
in-scope rows, and writes <work>/requests.tsv (module, function, in scope, outcome, class,
reason), the input of a before/after comparison. Exits 1 when a request failed, a refusal is in no
class, a points file has no rows file, or the fingerprints name more than one commit of the Lean
sources, certify executable or corpus revision (the tree's commit may differ between calls when
only other files changed), or a corpus revision other than the one of the corpus reports
(audit/corpus/out, or `--out`).
"""

import collections
import glob
import json
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(HERE))
import scope  # noqa: E402

TOTAL = r'f\.codegen\.total'

# (class, pattern) in order; the reason has the function's name replaced by `f`.
CLASSES = [
    ('not decided by this run', r'^f is not a function that this run of certify decided'),
    ('not certified by this run', r'^f is not certified: '),
    # An older bridge takes a scalar result only ("... and a scalar result"); the current one
    # also a tagged Nat result ("... and a scalar or tagged Nat result",
    # `entry_runs_of_value_total`), which is refused only for its arguments or runtime interface.
    ('total with a result of another representation',
     rf'^f has the total {TOTAL} at level 3: every runtime interface; [^;]* -> '
     r'(?!scalar, not)(?P<detail>.*?), not at every runtime interface with scalar arguments and '
     r'a scalar result'),
    ('total with a result of another representation',
     rf'^f has the total {TOTAL} at level 3: every runtime interface; [^;]* -> '
     r'(?!(?:scalar|tagged Nat < 2\^63), not)(?P<detail>.*?), not at every runtime interface'),
    ('total with an argument of another representation',
     rf'^f has the total {TOTAL} at level 3: every runtime interface; (?P<detail>.*?) -> '
     r'(?:scalar|tagged Nat < 2\^63), not at every'),
    ('total at a restricted runtime interface',
     rf'^f has the total {TOTAL} at level 3: (?P<detail>[^;]*);'),
    ('claim under premises', r'^f is certified under the premises (?P<detail>\S+)'),
    ('C not printed by the transparent emitter',
     r'^f is certified, but the transparent emitter does not print its C'),
    # A route of certify that states its refinement under a premise at the entry (a heap shape,
    # counts, warm once cells, the initial memory) states no total.
    ('no total: a route under an entry premise (shaped, counted, once, ground)',
     rf'^f is certified without the total {TOTAL}: the (?P<detail>shaped|counted|once|ground) route '
     r'states no total'),
    # A parameter or result type that no total takes (several patterns, one class).
    ('no total: a parameter or result type that the total does not take',
     rf'^f is certified without the total {TOTAL}: (?:the callee route: |module: )?the result type '
     r'(?P<detail>.*?) is not Bool, an unsigned integer type or an enumeration'),
    ('no total: a parameter or result type that the total does not take',
     rf'^f is certified without the total {TOTAL}: (?:the callee route: |module: )?the parameter '
     r'\S+ has the type (?P<detail>.*?), which is not Bool, an unsigned integer type or an enumeration'),
    ('no total: a parameter or result type that the total does not take',
     rf'^f is certified without the total {TOTAL}: (?:the callee route: |module: )?an '
     r'(?P<detail>Option UInt32) parameter, and the result has the type'),
    ('no total: a parameter or result type that the total does not take',
     rf'^f is certified without the total {TOTAL}: (?:the callee route: |module: )?\d+ parameters '
     r'have the type (?P<detail>.*?) \(the input-image route takes one\)'),
    ('no total: the result type depends on the parameters',
     rf'^f is certified without the total {TOTAL}: (?:the callee route: |module: )?the result type '
     r'depends on the parameters'),
    ('no total: the kernel rejects the statement',
     rf'^f is certified without the total {TOTAL}: (?:the callee route, |module: )the kernel rejects'),
    ('no total: other reason',
     rf'^f is certified without the total {TOTAL}: (?P<detail>[^:;(]*)'),
    ('no total, no reason printed', rf'^f is certified without the total {TOTAL}$'),
    # The entry of R4 returns an `int` (README.md, "What it proves"). In the oldest logs a
    # UInt64, USize or Float result is refused by the C return type (`add`); in later ones a 64-bit
    # result is proved (`lean only` in older logs, bridged in the current ones), and a result whose Clight
    # value is neither a 32-bit integer at an `int` type nor a 64-bit one at a `long` (or
    # pointer) type is refused by `wordOf`.
    ('result outside the int entry (UInt64, USize or Float)',
     r'^the C function of f returns (?P<detail>.*), not an int type|'
     r'^the Clight value of the result .* is (?P<value>.*), not a 32-bit integer, and the entry '
     r'returns an int|'
     r'^the Clight value of the result .* is .* at the C return type (?P<type>.*), neither a '
     r'32-bit integer'),
    ('a parameter without a LeanScalar type (no point)',
     r'^f has \d+ parameters and the request \d+ arguments|which no LeanScalar encodes'),
    ('point not of the type of the total', r'^the arguments of the request are a '),
    ('total not the premise of entry_runs_of_total',
     rf'^{TOTAL} is not a total at every runtime interface with scalar arguments'),
    ('total with outputs a relation that pins no scalar (entry_runs_of_value_total)',
     rf'^{TOTAL} is a total with outputs a relation, and '),
    ('not a constant of the bridge environment', r'^f is not a constant of the bridge environment|'
     r'^f has no (certificate|definition) '),
    ('a reached constant differs from the module .olean', r'^at the \.olean of '),
    ('certifying environment disagrees with the bridge environment',
     r'^\d+ of the \d+ constants of the certifying environment'),
    ('axiom outside the standard three', r'bridge declarations depend on axioms outside'),
    # the value of the row at its point is no numeral to Lean's kernel (its reduction in
    # LeanCodegenCertify/Bridge.lean): at a USize, `System.Platform.numBits` is an opaque constant,
    # so a USize result (`(f point).toUInt64.toNat` stops at a `decide` on `2 ^ numBits`, RandomSeed
    # sample05) and a USize argument compared with a USize literal (`(0 : USize) == 4294967295`
    # does not reduce, so `(f point).toNat` stops at `.toBitVec.toFin.1`, sample29) stay stuck;
    # detail `System.Platform.numBits` when the reason names it, `a stuck projection` at
    # `.toBitVec.toFin.1`.  natValue finds such a value with an equation by the
    # cases of `numBits_eq`, and the reason of a value it does not find follows `no value with a
    # proof is found: `: detail `a value that differs between 32 and 64 bits` (no literal) and
    # `the recursion depth` (Lean's reduction ran out of it) before the two above
    ('no entry at the point: the kernel reduces the value at the point to no numeral',
     r'^no entry at the point: the kernel reduces .* not a numeral'),
]


# The exit codes of a certify run with `--bridge` that ends its bridge: 0 (every request bridged
# and the module written) and 1 (a request refused; the module of the bridged ones written or not).
ORDINARY = ('0', '1')
# The fingerprint keys that every batch naming one request must agree on.
PROVENANCE = ('sources', 'certify', 'corpus', 'cap')


def fingerprints(work):
    """The fingerprint files: {list hash: {key: value}}."""
    found = {}
    for path in sorted(glob.glob(os.path.join(work, 'fingerprint', '*'))):
        entries = {}
        for line in open(path):
            key, _, value = line.rstrip('\n').partition(' ')
            entries[key] = value
        found[os.path.basename(path)] = entries
    return found


def points_of(path):
    """(module, request, point) of every POINT line of the file `path`, in order."""
    found = []
    if os.path.exists(path):
        for line in open(path, errors='replace'):
            parts = line.rstrip('\n').split('\t')
            if len(parts) == 4 and parts[0] == 'POINT':
                found.append(tuple(parts[1:]))
    return found


def batches(work):
    """{list hash: batch} of every `rows-<list>.json` of `work`: its corpus revision, rows,
    POINT lines and the exit code of Points.lean (None when not recorded), and the errors: a
    points file without a rows file."""
    found, errors = collections.OrderedDict(), []
    for path in sorted(glob.glob(os.path.join(work, 'rows-*.json'))):
        name = os.path.basename(path)[len('rows-'):-len('.json')]
        with open(path) as f:
            data = json.load(f)
        exit_path = os.path.join(work, f'points-{name}.exit')
        code = open(exit_path).read().split()[0] if os.path.exists(exit_path) else None
        found[name] = {'revision': data.get('revision'), 'rows': data.get('rows', []),
                       'points': points_of(os.path.join(work, f'points-{name}.tsv')),
                       'points exit': code}
    for path in sorted(glob.glob(os.path.join(work, 'points-*.tsv'))):
        name = os.path.basename(path)[len('points-'):-len('.tsv')]
        if name not in found:
            errors.append(f'{path} has no rows file rows-{name}.json: its requests are not in '
                          f'the inventory')
    return found, errors


def user_name(components):
    """The request of a row: `privateToUserName` of the name of `components` (without the private
    prefix `_private.<module>.<n>`), printed unescaped, as Points.lean prints it."""
    if components[:1] == ['_private']:
        numbers = [i for i, c in enumerate(components) if isinstance(c, int)]
        if numbers:
            components = components[numbers[0] + 1:]
    return '.'.join(str(c) for c in components)


def unescape(name):
    """`name` as `Name.toString (escape := false)` prints it."""
    return name.replace('«', '').replace('»', '')


def not_exported_class(reason):
    """The class of a result that is proved but not exported, from the reason of its line
    `bridge f: not exported: <reason>` (`Bridge.add`): `the tagged word lean_box(n)` for a tagged
    `Nat` result at the pointer type `lean_object *`, `the 64-bit result` for a `UInt64` or `USize`
    result at `unsigned long` (also the older reason, which says `the 64-bit result` for
    both and named the C return type: `CType.long` or a `.pointer` type), another type otherwise."""
    if 'lean_box(n)' in reason or ('CType.long' not in reason and '.pointer' in reason):
        return 'a tagged Nat result (lean_box(n) at lean_object *)'
    if '64-bit result' in reason or 'CType.long' in reason:
        return 'an unsigned long result (UInt64 or USize)'
    return 'a result type other than int'


def outcomes(path):
    """({function: (outcome, reason)}, the counts (bridged, refused) of the `bridge summary` line
    or None, the last `certify --bridge:` line, the path of the line `wrote <module> to <path>`
    or None) of the log of one run. The outcome of a request with the line `check of f at the
    .olean of M` is `bridged` (`lean only` with `bridge f: not exported: ...`) here; `summarize`
    makes it `checked` when the run published no module."""
    found = {}
    exported_not = {}
    summary = None
    error = ''
    published = None
    for line in open(path, errors='replace'):
        line = line.rstrip('\n')
        # certify prints the names escaped (`«`, `»`); the requests are the names unescaped
        m = re.match(r'^bridge (\S+): refused: (.*)$', line)
        if m:
            found[unescape(m.group(1))] = ('refused', m.group(2))
            continue
        m = re.match(r'^bridge (\S+): not exported: (.*)$', line)
        if m:
            exported_not[unescape(m.group(1))] = m.group(2)
            continue
        m = re.match(r'^check of (\S+) at the \.olean of ', line)
        if m:
            found[unescape(m.group(1))] = ('bridged', '')
            continue
        m = re.match(r'^bridge summary: (\d+) bridged, (\d+) refused', line)
        if m:
            summary = (int(m.group(1)), int(m.group(2)))
            continue
        m = re.match(r'^wrote \S+ to (.+)$', line)
        if m:
            published = m.group(1)
            continue
        if line.startswith('certify --bridge: '):
            error = line
    for function, reason in exported_not.items():
        if found.get(function, ('',))[0] == 'bridged':
            found[function] = ('lean only', f'not exported: {not_exported_class(reason)}')
    return found, summary, error, published


def run_of(work, module, batch):
    """(code, seconds, list, found, published, error, failure) of the run of `module`: the exit
    record and the outcomes of its log, whether the run published its bridge module (the line
    `wrote <module> to <path>` of `Bridge.run`, after the transfer, the axiom audit of the written
    module and `publish`, and a file at that path; at exit 0, or at exit 1 with the bridged
    requests of a run that refused others), the last `certify --bridge:` line of the log, and the
    reason the run did not complete ('' when it did); `batch` is the batch of the list the exit
    record names, or None."""
    exit_path = os.path.join(work, 'log', f'{module}.exit')
    if not os.path.exists(exit_path):
        return 'none', '0', None, {}, False, '', 'no exit record: the run did not end'
    status = (open(exit_path).read().split() + ['', '', ''])[:3]
    code, seconds, name = status
    log = os.path.join(work, 'log', f'{module}.log')
    found, summary, error, written = outcomes(log) if os.path.exists(log) else \
        ({}, None, '', None)
    published = written is not None and os.path.isfile(written)
    def fail(why):
        return code, seconds, name, found, False, error, why
    if batch is None:
        return fail(f'the exit record names the list {name or "?"}, which has no rows file')
    runs = len([p for p in batch['points'] if p[0] == module and p[2] != '?'])
    if code not in ORDINARY:
        why = ' (the cap)' if code in ('124', '137') else ''
        return fail(f'the run did not complete: certify exit {code}{why}')
    if summary is None:
        return fail(f'the run did not complete: no bridge summary line (certify exit {code})')
    if sum(summary) != runs:
        return fail(f'the bridge summary counts {sum(summary)} requests and the run had {runs}')
    if (code == '0') != (summary[1] == 0):
        return fail(f'certify exit {code} with {summary[1]} refused' +
                    (f': {error}' if error else ''))
    if code == '0' and written is None:
        return fail('certify exit 0 without the line `wrote <module> to <path>`: the bridge '
                    'module was not published')
    if written is not None and not published:
        return fail(f'the bridge module {written} that the log says certify wrote is not a file')
    return code, seconds, name, found, published, error, ''


def classify(function, reason):
    """(class, detail) of the refusal `reason` of `function`; class None when none matches."""
    text = re.sub(r'(?<![\w.\'])' + re.escape(function) + r'(?![\w\'])', 'f', reason)
    for name, pattern in CLASSES:
        m = re.search(pattern, text)
        if m:
            groups = m.groupdict()
            detail = groups.get('detail') or groups.get('value') or groups.get('type') or ''
            if name.startswith('no entry at the point: '):
                stuck = re.search(r'\.toBitVec\.toFin\.1 not a numeral', text)
                found = r'no value with a proof is found: .*'
                differs = re.search(found + r' at 32 bits and .* at 64 bits', text)
                depth = re.search(found + r'maximum recursion depth', text)
                detail = 'a value that differs between 32 and 64 bits' if differs else \
                    'the recursion depth' if depth else \
                    'System.Platform.numBits' if 'System.Platform.numBits' in text else \
                    'a stuck projection' if stuck else ''
            if name == 'total with an argument of another representation':
                # the representations other than `scalar` among the arguments, once each
                detail = ' and '.join(sorted({d for d in detail.split(', ') if d != 'scalar'}))
            # `CType.long Signedness.unsigned { }`, without the namespace of the Clight syntax
            return name, re.sub(r'LeanCodegen\.CompCert\.V318\.Clight\.', '', detail).strip()
    return None, ''


def in_scope_rows(out):
    """The (module, request name) of the certified corpus rows in the release scope."""
    rows = set()
    for module, report in scope.reports(out):
        for f in report.get('functions', []):
            if f.get('status') == 'certified' and scope.classify(f)[0] == scope.IN_SCOPE:
                rows.add((module, re.sub(r'^_private(\.[^.]+)*?\.\d+\.', '', f['name'])))
    return rows


def tally(records, title):
    """Print the totals and the refusal classes of `records`."""
    counts = collections.Counter(r['outcome'] for r in records)
    print(f'{title}: {len(records)} requests, {counts["bridged"]} bridged, {counts["lean only"]} '
          f'lean only (not exported), {counts["checked"]} checked (not published), '
          f'{counts["refused"]} refused, {counts["failed"]} failed')
    classes = collections.Counter()
    details = collections.defaultdict(collections.Counter)
    example = {}
    for r in records:
        if r['outcome'] != 'refused':
            continue
        cls = r['class'] or 'unclassified'
        classes[cls] += 1
        if r['detail']:
            details[cls][r['detail']] += 1
        example.setdefault(cls, r)
    for rank, (cls, n) in enumerate(classes.most_common(), 1):
        e = example[cls]
        print(f'  {rank}. {n}\t{cls}')
        for detail, k in details[cls].most_common():
            print(f'       {k}\t{detail}')
        print(f'       e.g. {e["module"]} {e["function"]}: {e["reason"][:240]}')


def inventory(work, found, prints):
    """{(module, row name): [(list, request, point, problem)]}, in the order of the batches and
    rows: each requested row with its POINT line in each batch that requests it (`problem` is ''
    or why the row has no point of its own), and the errors of the batches."""
    requested = collections.OrderedDict()
    errors = []
    for name, batch in found.items():
        rows, points = batch['rows'], batch['points']
        if name not in prints:
            errors.append(f'the batch {name} has no fingerprint')
        elif prints[name].get('corpus') != str(batch['revision']):
            errors.append(f'the batch {name}: its rows are of the corpus {batch["revision"]} '
                          f'and its fingerprint names {prints[name].get("corpus")}')
        if name in prints and 'points' in prints[name] and \
                prints[name].get('requests') != str(len(rows)):
            errors.append(f'the batch {name}: its fingerprint names {prints[name].get("requests")} '
                          f'requests and its rows file has {len(rows)} rows')
        if len(points) > len(rows):
            errors.append(f'the batch {name} has {len(points)} POINT lines for {len(rows)} rows')
        for k, row in enumerate(rows):
            request = user_name(row['nameComponents'])
            point, problem = None, ''
            if k < len(points):
                module, printed, point = points[k]
                if module != row['module'] or unescape(printed) != request:
                    point, problem = None, f'the POINT line {k + 1} of points-{name}.tsv is ' \
                        f'{module} {printed}, not this row'
            else:
                stop = f'exit {batch["points exit"]}' if batch['points exit'] else 'its output'
                problem = f'no POINT line: Points.lean ({stop}) ends after {len(points)} of the ' \
                    f'{len(rows)} rows of the batch {name}'
            requested.setdefault((row['module'], row['name']), []).append(
                (name, request, point, problem))
        if batch['points exit'] not in (None, '0') and len(points) == len(rows) and \
                all(p[2] != '?' for p in points):
            errors.append(f'the batch {name}: Points.lean exit {batch["points exit"]} with a '
                          f'point for every row')
    return requested, errors


def overlaps(found, prints, requested):
    """The rejected requests {(module, row name): reason}: a request that several batches name
    when they disagree on a key of PROVENANCE or on the rows of its module."""
    rejected = {}
    rows_of = {(name, m): sorted(r['name'] for r in b['rows'] if r['module'] == m)
               for name, b in found.items() for m in {r['module'] for r in b['rows']}}
    for (module, row), entries in requested.items():
        names = [e[0] for e in entries]
        if len(names) < 2:
            continue
        keys = [k for k in PROVENANCE if len({prints.get(n, {}).get(k) for n in names}) > 1]
        if keys:
            rejected[(module, row)] = f'the batches {", ".join(names)} request it with ' \
                f'different {", ".join(keys)}'
        elif len({tuple(rows_of[(n, module)]) for n in names}) > 1:
            rejected[(module, row)] = f'the batches {", ".join(names)} request different rows ' \
                f'of {module}'
    return rejected


def summarize(work, out):
    prints = fingerprints(work)
    for name, entries in prints.items():
        print(f'# fingerprint {name}: ' + '; '.join(f'{k} {v}' for k, v in entries.items()))
    found, errors = batches(work)
    for name, batch in found.items():
        print(f'# batch {name}: {len(batch["rows"])} rows, {len(batch["points"])} POINT lines, '
              f'Points.lean exit {batch["points exit"] or "not recorded"}')
    keys = ('sources', 'certify', 'corpus')
    mixed = [k for k in keys if len({e.get(k) for e in prints.values()}) > 1]
    for k in mixed:
        print(f'measure: the fingerprints name more than one {k}')
    corpus = scope.revision(out)
    stale = [n for n, e in prints.items() if e.get('corpus') != str(corpus)]
    for name in stale:
        print(f'measure: the fingerprint {name} names the corpus {prints[name].get("corpus")}, '
              f'and {out} is at {corpus}')
    requested, more = inventory(work, found, prints)
    errors += more
    rejected = overlaps(found, prints, requested)
    scoped = in_scope_rows(out)
    records = []
    runs = {}
    modules = collections.OrderedDict()
    for (module, row), entries in requested.items():
        modules.setdefault(module, []).append((row, entries))
    for module, rows in modules.items():
        exit_path = os.path.join(work, 'log', f'{module}.exit')
        name = (open(exit_path).read().split() + ['', '', ''])[2] \
            if os.path.exists(exit_path) else None
        run = run_of(work, module, found.get(name))
        code, seconds, name, outcome_of, published, error, failure = run
        for row, entries in rows:
            entry = next((e for e in entries if e[0] == name), None)
            request = entry[1] if entry else entries[0][1]
            if (module, row) in rejected:
                outcome, reason = 'failed', f'overlap rejected: {rejected[(module, row)]}'
            elif failure:
                outcome, reason = 'failed', failure
            elif entry is None:
                outcome, reason = 'failed', f'the run of {module} is of the batch {name}, which ' \
                    f'does not request it'
            elif entry[3]:
                outcome, reason = 'failed', entry[3]
            elif entry[2] == '?':
                outcome, reason = 'failed', 'the row names no constant of the imported ' \
                    'environment (the point ?)'
            else:
                outcome, reason = outcome_of.get(request, (
                    'failed', f'no line for it in the log of a completed run (certify exit '
                    f'{code})'))
                if outcome in ('bridged', 'lean only') and not published:
                    # Bridge.run checked its declarations (the kernel, the .olean of M) but wrote
                    # no module (exit 1): the module failed after the checks (`error` says why),
                    # or, in an older log, another request of the run was refused.
                    outcome, reason = 'checked', f'checked, not published: certify wrote no ' \
                        f'bridge module of {module}' + (f' ({error})' if error else '') + \
                        (f' ({reason})' if outcome == 'lean only' else '')
            cls, detail = classify(request, reason) if outcome == 'refused' else (None, '')
            records.append({'module': module, 'function': request, 'outcome': outcome,
                            'reason': reason, 'class': cls, 'detail': detail,
                            'scope': (module, request) in scoped})
        n = collections.Counter(r['outcome'] for r in records if r['module'] == module)
        state = f'failed: {failure}' if failure else \
            ('completed' if code == '0' else 'completed with refusals')
        print(f'{module}: exit {code} ({state}), {seconds} s, batch {name}, {len(rows)} requests, '
              f'{n["bridged"]} bridged, {n["lean only"]} lean only, {n["checked"]} checked, '
              f'{n["refused"]} refused, {n["failed"]} failed')
    with open(os.path.join(work, 'requests.tsv'), 'w') as f:
        for r in records:
            f.write('\t'.join([r['module'], r['function'], 'in scope' if r['scope'] else '-',
                               r['outcome'], r['class'] or '', r['reason']]) + '\n')
    twice = sum(1 for entries in requested.values() if len(entries) > 1)
    print(f'# {len(modules)} modules, {len(requested)} requests over {len(found)} batches '
          f'({twice} requested by more than one)')
    tally(records, 'all certified rows')
    tally([r for r in records if r['scope']], 'rows in the release scope (scope.py)')
    failed = [r for r in records if r['outcome'] == 'failed']
    unclassified = [r for r in records if r['outcome'] == 'refused' and r['class'] is None]
    for error in errors:
        print(f'measure: {error}')
    for r in failed[:20]:
        print(f'failed: {r["module"]} {r["function"]}: {r["reason"][:240]}')
    for r in unclassified[:20]:
        print(f'unclassified: {r["module"]} {r["function"]}: {r["reason"][:240]}')
    ok = not failed and not unclassified and not mixed and not stale and not errors and records
    print(f'MEASURE_EXIT={0 if ok else 1}')
    return 0 if ok else 1


def main(argv):
    out = scope.OUT
    if argv[:1] == ['--out'] and len(argv) >= 2:
        out, argv = argv[1], argv[2:]
    if len(argv) != 1:
        print(__doc__, file=sys.stderr)
        return 2
    return summarize(argv[0], out)


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
