#!/usr/bin/env python3
# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Authors: Robert Joseph George
"""The rows of a release batch (rows.sh; README.md here, "The release batch").

    rows.py select MEASURE_WORK
    rows.py summary MEASURE_WORK CERTIFY_WORK STAGES C5_LOG RELEASE_TXT OUT_TSV
    rows.py refusal ASSUMPTIONS_TXT
    rows.py c4 FAILED_TXT CERTIFY_RUNS TABLE OUT_TSV
    rows.py must MUST_LIST TABLE OUT
    rows.py kept MUST_LIST ROWS_TSV
    rows.py requests FILE
    rows.py requested REQUESTS_TXT CERTIFY_WORK MEASURE_WORK

`select` prints the requests of the second certify run, one triple `<module> <function>
<point>` per line: every row of MEASURE_WORK/requests.tsv (summary.py, after measure.sh's run of
every certified row of the modules) that is in the release scope (scope.py) and `bridged`, at
the point of its POINT line (Points.lean, `<row>:0` per scalar parameter or `-`).  Nothing is
written by hand per row: the requests come from the corpus reports (requests.py rows), the
points from the imported environment (Points.lean), the outcomes from certify's logs
(summary.py).

`summary` gives every in-scope row of requests.tsv one result: `compiled` when the row's release
application `<tag>_release` is checked by release.py --apply (RELEASE_TXT: compiled by Rocq, its
Print Assumptions in fail mode against the allow-list), and otherwise `refused` at its first
failing stage, with its class:

  certify --bridge  the outcome of the first certify run (measure.sh) when it is not
                    `bridged`: `lean only` (no Rocq entry: a `long` or pointer return type,
                    at an older certify only), `refused` with summary.py's class,
                    `checked` or `failed`;
  export            a row whose instance compose.sh refused at its assumption check (the class
                    and detail of its line in refused.tsv, next to STAGES: rows.sh runs compose.sh
                    with CERTIFY_REFUSED), or a bridged row without its line in
                    CERTIFY_WORK/entries.txt: the stage that failed (the second certify run,
                    generate.py or compose.sh, from STAGES);
  front end         c5.sh --table did not reach the row (C0: no build/frontend/c/<S>Wrap.c or
                    no Compare<S>Wrap.vo; EmitRows.lean's certify-missing.txt reason); or the
                    row's module failed c4.sh (class `c4`, its reason: the row's line in
                    c4-failed.tsv next to STAGES, written by `rows.py c4`); or C0 failed, or c4.sh
                    failed as a whole (STAGES: a c4 failure that `rows.py c4` did not split into
                    rows, so no `c4-rows 0` line);
  c5 instance       the row's c5.sh failed (its first FAIL line) or is uncovered;
  release           release.py --apply's status of the row when its application is not checked.

STAGES is rows.sh's record, one line `<stage> <exit code> <seconds>` per stage run.  Writes
OUT_TSV (module, function, result, stage, class, detail, release, box, compiles) and prints one
line per row, one line `# rows <module>: release application compiled at N of M in-scope rows;
refused: ...` per module and the total `release application compiled at N of M in-scope rows`.
Exits 0 (the result is the count; rows.sh's exit is the stages').

`c4` (so that one row's module failing c4.sh does not stop every row) splits a
failed c4.sh run into rows: FAILED_TXT is c4.sh's build/frontend/c4/failed.txt (one line
`<module>\t<reason>` per module that failed or was skipped), CERTIFY_RUNS
build/frontend/c/certify-runs.txt (`<S> <expected> <module> <function> <ENTRY>`, the module of
the row S is `<S>Wrap`).  Writes OUT_TSV, one line `<S>\t<reason>` per failed row, and removes
those rows from TABLE (the certify rows that c5.sh --table reads, `<module> <function> ...`).
Exits 1, writing nothing, when FAILED_TXT is missing (c4.sh stopped before it had checked every
module: a common file, or a module's check that stopped), lists no module, or names a module that
is not a certify row (one of c4.sh's own modules, or `-`: c4.py table): then c4.sh failed for
every row.

`must` writes OUT, the C5_MUST_LIST of a batch: the lines `<module>
<function>` of MUST_LIST (measure/must-pass.txt: the rows that once compiled at the release
application of a merged tree; `#` lines are comments) that are rows of TABLE, the certify table
c5.sh --table reads, because c5.sh fails a line that names no row of its table (c5.sh:271-272).
`kept` exits 1, with one line per row, when a row of MUST_LIST is a row of ROWS_TSV (`summary`'s
OUT_TSV: the in-scope rows of the batch) whose result is not `compiled`, wherever it stopped
(refused at certify --bridge, at compose.sh's assumption check, at c4, at c5 or at release): a
row that once passed must keep passing.  The rows of MUST_LIST outside the batch are not checked.
Both exit 2 when MUST_LIST is missing or has a line that is not two fields.

`requests` and `requested` are rows.sh's ROWS_REQUESTS mode: a
batch at requests given by hand, for a module that certify takes and the corpus has no report of
(LeanCodegenTest.Codegen.Calls: requests.py rows exits 1 at a module without a report, so
measure.sh cannot list its rows).  `requests` prints the requests of FILE, one triple `<module>
<function> <point>` per line (select's form; `#` lines and empty lines are comments), and exits 2,
printing nothing, when a line is not three fields, when a (module, function) is given twice or
when FILE has no request.  `requested` writes MEASURE_WORK/requests.tsv, summary.py's form, after
the batch's certify run at REQUESTS_TXT (rows.sh's requests.txt): one record per request with the
scope `requested` (not scope.py's release scope, which needs a corpus report) and the outcome of
the request in the run's log CERTIFY_WORK/log/certify-<tag>.log (run.sh's tag of the module), from
summary.py's `outcomes` and `classify`: `bridged`, `lean only` or `refused` with its class as
summary.py gives them, `checked` when certify wrote no bridge module, and `failed` when the log is
missing (certify was not run or the module's log was removed after an earlier module failed) or
has no line for the function.  `summary` counts a batch whose rows are all `requested` as `N of M
requested rows`.
`refusal` prints the refusal `<class>\t<detail>` of an instance from the output of
check_assumptions.py in fail mode (compose.sh's log/assumptions-<instance>.txt): class
`needs unsafe-hierarchy import flags` when every unlisted assumption is an unsafe-hierarchy import
flag (no such flag is added to the list; the lemmas
that need one are re-proved, roots/lerefl.py), and `assumptions` otherwise; detail `K of N
assumptions not in <list>: <count> <kind> ...; <F> name families: <family> ...; under <prefix>
<count> ...`.  Each unlisted line is a flag `<name>@<kind>` or an
`unparsed line: <name> relies on an unsafe` (a flag whose message Rocq wrapped after `unsafe`,
counted as kind `unsafe-hierarchy, wrapped`); the family of a flagged name is the shortest
flagged base name (the last component, without `_inst<k>`) that equals it or is a prefix of it
followed by `_` (an inductive and its constructors).  Exits 1 when the file has no unlisted
assumption (the check did not fail).

The last three columns are the row's hooks, from its line in CERTIFY_WORK/entries.txt and
release.py's names (`row_ids`), `-` for a row without a line (a row refused at its assumption
check has its line and its names; rows.sh leaves it out of the table that the front end and
release.py read, so they are names only): `release` the application
`Release.Release<rowid>.<tag>_release`; `box` its hypothesis `runs`, the Rocq statement
`Bridge.EvalExpr.Box Bridge.ImportStep.<entry>_Runs` that the Lean theorem `<const>_runs` is
bound to (the Box discharge replaces it by the imported proof); `compiles` its hypothesis
`compiles`, the theorem `Frontend.Compiles<rowid>.<tag>_compiles` of `Compiler.transf_clight_program
Compare<X>.E = OK tp` that release.py looks for in `<c4>/Compiles<rowid>.v` (the compilation
equation per row).
"""

import collections
import glob
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from release import row_ids  # noqa: E402  (c5.sh's and release.py's names of a row)


def hooks(module, function, const):
    """(release, box, compiles) of a row with the Lean entry constant `const`."""
    if const in (None, '-'):
        return '-', '-', '-'
    s, x, rowid, tag = row_ids({'module': module, 'function': function, 'const': const})
    entry = const.replace('.', '_')
    return (f'Release.Release{rowid}.{tag}_release',
            f'Bridge.EvalExpr.Box Bridge.ImportStep.{entry}_Runs (bound to {const}_runs)',
            f'Frontend.Compiles{rowid}.{tag}_compiles : Compiler.transf_clight_program Compare{x}.E = OK tp')


def requests_tsv(work):
    """The records of summary.py's requests.tsv: module, function, in scope, outcome, class,
    reason (none when measure.sh wrote no requests.tsv)."""
    rows = []
    if not os.path.exists(os.path.join(work, 'requests.tsv')):
        return rows
    with open(os.path.join(work, 'requests.tsv'), errors='replace') as f:
        for line in f:
            parts = line.rstrip('\n').split('\t')
            if len(parts) >= 6:
                rows.append({'module': parts[0], 'function': parts[1],
                             'scope': parts[2] in ('in scope', 'requested'),
                             'requested': parts[2] == 'requested', 'outcome': parts[3],
                             'class': parts[4], 'reason': '\t'.join(parts[5:])})
    return rows


def measure_summary():
    """measure/summary.py as a module (its `outcomes`, `classify`, `unescape`)."""
    import importlib.util
    spec = importlib.util.spec_from_file_location('measure_summary', os.path.join(HERE, 'measure', 'summary.py'))
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def requests(path):
    """The triples of the request file `path` of rows.sh's ROWS_REQUESTS, or a reason it is not one."""
    triples, seen = [], set()
    for n, line in enumerate(open(path), 1):
        parts = line.split()
        if not parts or parts[0].startswith('#'):
            continue
        if len(parts) != 3:
            return None, f'{path}:{n}: {len(parts)} fields, not `<module> <function> <point>`'
        if (parts[0], parts[1]) in seen:
            return None, f'{path}:{n}: ({parts[0]}, {parts[1]}) is requested twice'
        seen.add((parts[0], parts[1]))
        triples.append(tuple(parts))
    if not triples:
        return None, f'{path} has no request'
    return triples, ''


def tag(module):
    """run.sh's tag of a module: each character other than a letter or a digit as `_<hex>_`."""
    return re.sub(r'[^A-Za-z0-9]', lambda m: '_%x_' % ord(m.group()), module)


def requested(requests_txt, certify, work):
    """Writes `work`/requests.tsv: the outcome of each request of `requests_txt` in its certify log."""
    ms = measure_summary()
    logs = {}
    records = []
    for line in open(requests_txt):
        parts = line.split()
        if len(parts) != 3:
            continue
        module, function = parts[0], parts[1]
        log = os.path.join(certify, 'log', f'certify-{tag(module)}.log')
        if module not in logs:
            logs[module] = ms.outcomes(log) if os.path.exists(log) else None
        got = logs[module]
        if got is None:
            outcome, reason = 'failed', f'no certify log {log} (certify not run, or the log was removed ' \
                'after an earlier module failed)'
        else:
            found, counts, error, written = got
            outcome, reason = found.get(ms.unescape(function), (
                'failed', f'no line for it in {log}' + (f' ({error})' if error else '')))
            if outcome in ('bridged', 'lean only') and not (written and os.path.isfile(written)):
                outcome, reason = 'checked', f'checked, not published: certify wrote no bridge module of ' \
                    f'{module}' + (f' ({error})' if error else '') + (f' ({reason})' if outcome == 'lean only' else '')
        cls = ms.classify(function, reason)[0] if outcome == 'refused' else None
        records.append([module, function, 'requested', outcome, cls or '', reason])
    os.makedirs(work, exist_ok=True)
    with open(os.path.join(work, 'requests.tsv'), 'w') as f:
        for r in records:
            f.write('\t'.join(r) + '\n')
    n = collections.Counter(r[3] for r in records)
    print(f'rows: requested: {len(records)} requests, ' + ', '.join(f'{v} {k}' for k, v in n.most_common()) +
          f' (written to {os.path.join(work, "requests.tsv")})')
    return 0


def points(work):
    """{(module, request): point} of every POINT line of the points files of `work`."""
    found = {}
    for path in sorted(glob.glob(os.path.join(work, 'points-*.tsv'))):
        with open(path, errors='replace') as f:
            for line in f:
                parts = line.rstrip('\n').split('\t')
                if len(parts) == 4 and parts[0] == 'POINT' and parts[3] != '?':
                    found[(parts[1], parts[2])] = parts[3]
    return found


def select(work):
    """The triples of the in-scope bridged rows, in the order of requests.tsv."""
    at = points(work)
    triples = []
    for r in requests_tsv(work):
        if r['scope'] and r['outcome'] == 'bridged' and (r['module'], r['function']) in at:
            triples.append((r['module'], r['function'], at[(r['module'], r['function'])]))
    return triples


def stages(path):
    """{stage: exit code} of rows.sh's record."""
    found = collections.OrderedDict()
    if os.path.exists(path):
        for line in open(path):
            parts = line.split()
            if len(parts) >= 2:
                found[parts[0]] = int(parts[1])
    return found


C5_ROW = re.compile(r'^c5 table: certify row (\d+) \((\S+), (\S+)\): (?:must-pass|not must-pass): '
                    r'(covered|uncovered|not reached|failed)(.*)$')
# the int as the table writes it: a signed one, or a malformed row's field (release.py)
RELEASE_ROW = re.compile(r'^release row (\d+) (\S+) \((\S+) (\S+), (\S+)\): (.*)$')
# release.py application(): `<name> checked: ...` or `<name> fails: ...`, where <name> is
# `Release.Release<rowid>.<tag>_release`, followed once the file is the generated text by
# ` (FrontendEntry.entry_compiled at ... and compiles only)`, or in the admitted-call form (release.py,
# ADM) ` (FrontendEntry.entry_compiled_at at Entry<rowid>.adm and ... and compiles only)`
APPLICATION = re.compile(r'^Release\.\S+_release(?: \(FrontendEntry\.entry_compiled(?:_at)? at .*? and compiles only\))? '
                         r'(checked|fails): ')


def c5_rows(path):
    """{(module, function): (status, rest)} of the certify rows of c5.sh --table's log."""
    found = {}
    if os.path.exists(path):
        for line in open(path, errors='replace'):
            m = C5_ROW.match(line.rstrip('\n'))
            if m:
                found[(m.group(2), m.group(3))] = (m.group(4), m.group(5).lstrip(' :'))
    return found


def release_rows(path):
    """{(module, function): (status, application)} of the row lines of release.txt."""
    found = {}
    if os.path.exists(path):
        for line in open(path, errors='replace'):
            m = RELEASE_ROW.match(line.rstrip('\n'))
            if m:
                rest = m.group(6)
                app = re.search(r'; application: (.*?); assembly theorem: ', rest)
                found[(m.group(3), m.group(4))] = (rest.split(';', 1)[0], app.group(1) if app else '')
    return found


def first_failed(record, names):
    """The first of `names` that rows.sh ran with a non-zero exit, or that it did not run."""
    for name in names:
        if record.get(name, None) != 0:
            return name, ('not run' if name not in record else f'exit {record[name]}')
    return None, ''


def result(r, entries, record, c5, release, refused=None, c4_failed=None):
    """(result, stage, class, detail) of one in-scope row; `refused` is refused_rows(),
    `c4_failed` c4_rows()."""
    key = (r['module'], r['function'])
    if r['outcome'] != 'bridged':
        cls = r['class'] or r['outcome']
        if r['outcome'] == 'lean only':
            # summary.py's reason `not exported: <the C return type>`: an older Rocq
            # entry took an int return type only
            cls = 'lean only: ' + re.sub(r'^not exported: ', '', r['reason']).split(' (')[0][:80]
        return 'refused', 'certify --bridge', cls, r['reason'][:300]
    instance = entries.get(key, '').rsplit('.', 1)[-1]
    if refused and instance in refused:
        cls, detail = refused[instance]
        return 'refused', 'export', cls, f'{instance}: {detail}'
    stage, why = first_failed(record, ['certify', 'generate', 'compose'])
    if stage is not None:
        return 'refused', 'export', stage, f'{stage} {why}'
    if key not in entries:
        return 'refused', 'export', 'no entry', 'bridged, no line in entries.txt'
    if c4_failed and instance in c4_failed:
        return 'refused', 'front end', 'c4', f'{instance}: {c4_failed[instance]}'[:300]
    # `c4-rows 0`: rows.py c4 split c4.sh's failure into its rows, so the other rows go on
    stage, why = first_failed(record, ['c0'] if record.get('c4-rows') == 0 else ['c0', 'c4'])
    if stage is not None:
        return 'refused', 'front end', stage, f'{stage} {why}'
    if key not in c5:
        stage, why = first_failed(record, ['c5'])
        return 'refused', 'c5 instance', 'no line', f'no c5.sh --table line ({stage or "c5"} {why})'
    status, rest = c5[key]
    if status == 'not reached':
        return 'refused', 'front end', 'not reached', rest[:300]
    if status != 'covered':
        return 'refused', 'c5 instance', status, rest[:300]
    if key not in release:
        stage, why = first_failed(record, ['release'])
        return 'refused', 'release', 'no line', f'no release.txt line (release {why})'
    rstatus, app = release[key]
    m = APPLICATION.match(app)
    if m and m.group(1) == 'checked':
        return 'compiled', 'release', '', app[:300]
    return 'refused', 'release', rstatus, app[:300]


CHECK_HEAD = re.compile(r'^\S+: (\d+) assumptions, (\d+) not in (\S+)')
UNSAFE_HIERARCHY = 'needs unsafe-hierarchy import flags'
UNSAFE_KINDS = {'unsafe-hierarchy', 'unsafe-hierarchy, wrapped'}
WRAPPED = re.compile(r'^unparsed line: (\S+) relies on an unsafe$')


def refusal(path):
    """(class, detail) of the refusal of an instance from check_assumptions.py's output at
    `path` (module docstring, `refusal`), or None when it lists no unlisted assumption."""
    lines = open(path, errors='replace').read().splitlines()
    m = CHECK_HEAD.match(lines[0]) if lines else None
    if not m or m.group(2) == '0':
        return None
    total, extra, listed = m.group(1), m.group(2), '/'.join(m.group(3).split('/')[-2:])
    flags = []
    for line in lines[1:]:
        if not line.startswith('  ') or line.startswith('  alias '):
            continue
        a = line[2:]
        w = WRAPPED.match(a)
        if w:
            flags.append((w.group(1), 'unsafe-hierarchy, wrapped'))
        elif a.startswith('unparsed line: '):
            flags.append((a, 'unparsed'))
        elif '@' in a:
            name, kind = a.split('@', 1)
            flags.append((name, kind.split(':')[0]))
        else:
            flags.append((a, 'other'))
    kinds = collections.Counter(k for _, k in flags)
    bases = {re.sub(r'_inst\d+$', '', n.rsplit('.', 1)[-1]) for n, k in flags if k != 'unparsed'}

    def family(b):
        return min((f for f in bases if b == f or b.startswith(f + '_')), key=len)
    families = sorted({family(b) for b in bases})
    prefixes = collections.Counter(n.rsplit('.', 1)[0] if '.' in n else '-' for n, k in flags if k != 'unparsed')
    detail = (f'{extra} of {total} assumptions not in {listed}: ' +
              ', '.join(f'{v} {k}' for k, v in kinds.most_common()) +
              f'; {len(families)} name families: {" ".join(families)}' +
              '; under ' + ', '.join(f'{k} {v}' for k, v in prefixes.most_common()))
    return (UNSAFE_HIERARCHY if set(kinds) <= UNSAFE_KINDS else 'assumptions'), detail


def refused_rows(stage_path):
    """{instance: (class, detail)} of refused.tsv next to rows.sh's STAGES record."""
    found = {}
    path = os.path.join(os.path.dirname(stage_path), 'refused.tsv')
    if os.path.exists(path):
        for line in open(path, errors='replace'):
            parts = line.rstrip('\n').split('\t')
            if len(parts) >= 3:
                found[parts[0]] = (parts[1], '\t'.join(parts[2:]))
    return found


def c4_rows(stage_path):
    """{instance: reason} of c4-failed.tsv (rows.py c4) next to rows.sh's STAGES record."""
    found = {}
    path = os.path.join(os.path.dirname(stage_path), 'c4-failed.tsv')
    if os.path.exists(path):
        for line in open(path, errors='replace'):
            parts = line.rstrip('\n').split('\t', 1)
            if len(parts) == 2:
                found[parts[0]] = parts[1]
    return found


def c4_split(failed_txt, certify_runs, table, out):
    """rows.py c4 (module docstring): 0 when every failed module is a certify row's."""
    if not os.path.exists(failed_txt):
        print(f'rows.py c4: no {failed_txt}: c4.sh stopped before it had checked every module', file=sys.stderr)
        return 1
    rows = {}
    for line in open(certify_runs):
        parts = line.split()
        if len(parts) >= 4:
            rows[parts[0] + 'Wrap'] = (parts[0], parts[2], parts[3])
    failed = []
    for line in open(failed_txt, errors='replace'):
        module, _, reason = line.rstrip('\n').partition('\t')
        if module not in rows:
            print(f'rows.py c4: {module} failed and is not a certify row: {reason}', file=sys.stderr)
            return 1
        failed.append((rows[module], reason))
    if not failed:
        print(f'rows.py c4: c4.sh failed and {failed_txt} lists no module', file=sys.stderr)
        return 1
    keys = {(m, f) for (_, m, f), _ in failed}
    kept = [line for line in open(table) if tuple(line.split()[:2]) not in keys]
    with open(out, 'w') as f:
        for (s, _, _), reason in failed:
            f.write(f'{s}\t{reason}\n')
    with open(table, 'w') as f:
        f.writelines(kept)
    return 0


def must_rows(path):
    """The `(module, function)` lines of a must-pass list (rows.py must), or None when one is malformed."""
    rows = []
    for line in open(path):
        if line.startswith('#') or not line.strip():
            continue
        parts = line.split()
        if len(parts) != 2:
            print(f'rows.py: {path}: not `<module> <function>`: {line.rstrip()}', file=sys.stderr)
            return None
        rows.append(tuple(parts))
    return rows


def must(must_list, table, out):
    """rows.py must (module docstring)."""
    if not os.path.exists(must_list) or (listed := must_rows(must_list)) is None:
        print(f'rows.py must: no must-pass list {must_list}, or a malformed line', file=sys.stderr)
        return 2
    have = set()
    if os.path.exists(table):
        for line in open(table):
            parts = line.split()
            if len(parts) >= 2 and not line.startswith('#'):
                have.add((parts[0], parts[1]))
    kept = [r for r in listed if r in have]
    with open(out, 'w') as f:
        f.writelines(f'{m} {fn}\n' for m, fn in kept)
    print(f'rows: must-pass: {len(kept)} of the {len(listed)} rows of {must_list} are rows of {table}, '
          f'written to {out}' + ''.join(f'; {m} {fn}' for m, fn in kept))
    return 0


def kept_rows(must_list, rows_tsv):
    """rows.py kept (module docstring)."""
    if not os.path.exists(must_list) or (listed := must_rows(must_list)) is None:
        print(f'rows.py kept: no must-pass list {must_list}, or a malformed line', file=sys.stderr)
        return 2
    got = {}
    if os.path.exists(rows_tsv):
        for line in open(rows_tsv, errors='replace'):
            parts = line.rstrip('\n').split('\t')
            if len(parts) >= 6:
                got[(parts[0], parts[1])] = parts[2:6]
    batch = [r for r in listed if r in got]
    lost = [(r, got[r]) for r in batch if got[r][0] != 'compiled']
    for (m, fn), (res, stage, cls, detail) in lost:
        print(f'rows: FAIL: must-pass row ({m}, {fn}) of {must_list}: {res} at {stage} ({cls}): {detail[:200]}')
    print(f'rows: must-pass: {len(batch)} of the {len(listed)} rows of {must_list} are rows of this batch; '
          f'{len(batch) - len(lost)} compiled, {len(lost)} not')
    return 1 if lost else 0


def count_line(label, results, rows='in-scope'):
    """`# rows <label>: release application compiled at N of M in-scope rows; refused: ...`
    (`requested rows` for a batch of ROWS_REQUESTS)."""
    n = sum(1 for _, (res, _, _, _) in results if res == 'compiled')
    by = collections.Counter(f'{stage}: {cls}' for _, (res, stage, cls, _) in results
                             if res != 'compiled')
    return (f'# rows {label}: release application compiled at {n} of {len(results)} {rows} rows; refused: ' +
            ('; '.join(f'{k} {v}' for k, v in by.most_common()) or 'none'))


def summary(argv):
    measure, certify, stage_path, c5_log, release_txt, out = argv
    entries = {}
    path = os.path.join(certify, 'entries.txt')
    if os.path.exists(path):
        for line in open(path):
            parts = line.split()
            if len(parts) >= 5 and not line.startswith('#'):
                entries[(parts[0], parts[1])] = parts[2]
    record = stages(stage_path)
    refused = refused_rows(stage_path)
    c4_failed = c4_rows(stage_path)
    c5 = c5_rows(c5_log)
    release = release_rows(release_txt)
    rows = [r for r in requests_tsv(measure) if r['scope']]
    results = [(r, result(r, entries, record, c5, release, refused, c4_failed)) for r in rows]
    with open(out, 'w') as f:
        for r, (res, stage, cls, detail) in results:
            hook = hooks(r['module'], r['function'], entries.get((r['module'], r['function'])))
            f.write('\t'.join([r['module'], r['function'], res, stage, cls, detail, *hook]) + '\n')
            print(f'rows: {r["module"]} {r["function"]}: {res}' +
                  (f' at {stage} ({cls}): {detail[:200]}' if res != 'compiled' else ''))
    modules = list(collections.OrderedDict.fromkeys(r['module'] for r in rows))
    kind = 'requested' if rows and all(r['requested'] for r in rows) else 'in-scope'
    for module in modules:
        print(count_line(module, [x for x in results if x[0]['module'] == module], kind))
    print(count_line(f'({len(modules)} modules: {" ".join(modules)})', results, kind))
    return 0


def main(argv):
    if argv[:1] == ['select'] and len(argv) == 2:
        for triple in select(argv[1]):
            print(' '.join(triple))
        return 0
    if argv[:1] == ['summary'] and len(argv) == 7:
        return summary(argv[1:])
    if argv[:1] == ['refusal'] and len(argv) == 2:
        got = refusal(argv[1])
        if got is None:
            print(f'rows.py refusal: {argv[1]} lists no unlisted assumption', file=sys.stderr)
            return 1
        print('\t'.join(got))
        return 0
    if argv[:1] == ['c4'] and len(argv) == 5:
        return c4_split(*argv[1:])
    if argv[:1] == ['must'] and len(argv) == 4:
        return must(*argv[1:])
    if argv[:1] == ['kept'] and len(argv) == 3:
        return kept_rows(*argv[1:])
    if argv[:1] == ['requests'] and len(argv) == 2:
        triples, why = requests(argv[1])
        if triples is None:
            print(f'rows.py requests: {why}', file=sys.stderr)
            return 2
        for triple in triples:
            print(' '.join(triple))
        return 0
    if argv[:1] == ['requested'] and len(argv) == 4:
        return requested(*argv[1:])
    print(__doc__, file=sys.stderr)
    return 2


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
