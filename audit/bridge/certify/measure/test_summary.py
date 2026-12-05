#!/usr/bin/env python3
# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Authors: Robert Joseph George
"""Tests of summary.py (the generality measure of `certify --bridge`) on made-up work
directories, without certify: the requested rows are the inventory.

  python3 audit/bridge/certify/measure/test_summary.py

Each case writes corpus reports, rows, points, fingerprints, logs and exit records under a
temporary directory, runs `summary.summarize`, and checks its exit code and the outcome of each
request in `requests.tsv`:

* truncated: Points.lean stops after the first of three rows (exit 1); the run of the module
  bridges that one; the two rows without a POINT line fail, and the summary exits 1;
* overlap: the batches [A, B] and [A, C] at the same fingerprint, the run of A from the second;
  each request of A counts once, and the summary exits 0; a second batch that requests other rows
  of A is rejected (the requests of A fail, exit 1);
* refusal and failure: a run that exits 1 with a refusal and its bridge summary is complete (the
  request is refused, in its class); a run at the cap (exit 124) and a run that exits 1 with no
  refusal (the bridge module was not written) fail their requests, and the summary exits 1;
* publication: a request is bridged only in a run that published its module (the line
  `wrote <module> to <path>` and its file, at exit 0 or, at exit 1 next to a
  refused request: `Bridge.run` publishes per request), checked in a run that refused another
  request and wrote no module; exit 0 without the line, the line without the file and a module
  without an exit record fail;
* classes: the older and the current refusal texts of certify fall in the same classes;
* not exported: a request proved with the line `bridge f: not exported: ...` is `lean only`
  (checked, when the run published no module) with the class of its result: a tagged `Nat` result
  (`lean_box(n)` at `lean_object *`) or an `unsigned long` one, at the older and the current texts
  of certify.

Prints one `PASS <case>` or `FAIL <case>: ...` line per case and exits 1 when a case fails.
"""

import contextlib
import io
import json
import os
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import summary  # noqa: E402

CORPUS = 'c0ffee000000'
FINGERPRINT = {'tree': 'aaaaaaaaaaaa', 'sources': 'bbbbbbbbbbbb', 'certify': 'cccccccccccccccc',
               'corpus': CORPUS, 'cap': '3600'}
REFUSAL = ('{f} is certified without the total {f}.codegen.total: the result type depends on '
           'the parameters')


def write(path, text):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, 'w') as f:
        f.write(text)


def corpus(out, rows):
    """Corpus reports with the certified rows {module: [name]} at the revision CORPUS."""
    for module, names in rows.items():
        functions = [{'name': n, 'nameComponents': n.split('.'), 'status': 'certified'}
                     for n in names]
        write(os.path.join(out, f'{module}.json'), json.dumps({'functions': functions}))
        write(os.path.join(out, f'{module}.run.json'),
              json.dumps({'latest': {'status': 'ok', 'commit': CORPUS, 'seconds': 1}}))


def batch(work, name, rows, points=None, points_exit=0, **changes):
    """The batch `name` of the rows [(module, function)]: its rows file, POINT lines (the first
    `points` rows, all by default), Points.lean exit code and fingerprint."""
    data = {'revision': CORPUS, 'rows': [{'module': m, 'name': f, 'nameComponents': f.split('.')}
                                         for m, f in rows]}
    write(os.path.join(work, f'rows-{name}.json'), json.dumps(data))
    printed = rows if points is None else rows[:points]
    write(os.path.join(work, f'points-{name}.tsv'),
          ''.join(f'POINT\t{m}\t{f}\tuint32:0\n' for m, f in printed))
    write(os.path.join(work, f'points-{name}.exit'), f'{points_exit}\n')
    entries = dict(FINGERPRINT, **changes)
    entries['requests'] = str(len(rows))
    entries['points'] = str(len(printed))
    write(os.path.join(work, 'fingerprint', name),
          ''.join(f'{k} {v}\n' for k, v in entries.items()))


def run(work, module, name, code, bridged=(), refused=(), extra=(), published=None):
    """The log and exit record of the run of `module` from the batch `name`; with `published`
    (by default at exit 0) the lines of `Bridge.run` after the summary, `wrote <module> to
    <path>` with a file at the path, as certify writes the bridge module (`published='no file'`:
    the line without the file)."""
    lines = [f'check of {f} at the .olean of {module}: the bridge declarations reach 0 of its '
             f'constants, each the same declaration there (a theorem by its type), and 1 '
             f'constants it lacks' for f in bridged]
    lines += [f'bridge {f}: refused: {REFUSAL.format(f=f)}' for f in refused]
    if code in (0, 1):
        lines.append(f'bridge summary: {len(bridged)} bridged, {len(refused)} refused')
    lines += list(extra)
    if published is None:
        published = code == 0
    if published:
        path = os.path.join(work, 'lean', module, 'BridgeCertify', f'{module}.olean')
        lines += [f'bridge module: imports {module}, with the 1 constants that the bridge '
                  f'declarations reach and its .olean lacks',
                  f'wrote BridgeCertify.{module} to {path}']
        if published != 'no file':
            write(path, 'olean')
    write(os.path.join(work, 'log', f'{module}.log'), ''.join(line + '\n' for line in lines))
    write(os.path.join(work, 'log', f'{module}.exit'), f'{code} 1 {name}\n')


def measure(root):
    """(exit code, {(module, function): (outcome, reason)}, printed text) of summary.py."""
    text = io.StringIO()
    with contextlib.redirect_stdout(text):
        code = summary.summarize(os.path.join(root, 'work'), os.path.join(root, 'out'))
    records = {}
    with open(os.path.join(root, 'work', 'requests.tsv')) as f:
        for line in f:
            module, function, _, outcome, _, reason = line.rstrip('\n').split('\t')
            records[(module, function)] = (outcome, reason)
    return code, records, text.getvalue()


def truncated(root):
    rows = [('A', 'A.f'), ('A', 'A.g'), ('A', 'A.h')]
    corpus(os.path.join(root, 'out'), {'A': ['A.f', 'A.g', 'A.h']})
    batch(os.path.join(root, 'work'), 'l1', rows, points=1, points_exit=1)
    run(os.path.join(root, 'work'), 'A', 'l1', 0, bridged=['A.f'])
    code, records, text = measure(root)
    assert code == 1, f'exit {code}'
    assert len(records) == 3, records
    assert records[('A', 'A.f')][0] == 'bridged', records
    for f in ('A.g', 'A.h'):
        outcome, reason = records[('A', f)]
        assert outcome == 'failed' and 'no POINT line' in reason, (f, outcome, reason)
    assert '3 requests, 1 bridged, 0 lean only (not exported), 0 checked (not published), 0 ' \
        'refused, 2 failed' in text, text


def overlap(root):
    out, work = os.path.join(root, 'out'), os.path.join(root, 'work')
    corpus(out, {'A': ['A.f', 'A.g'], 'B': ['B.f'], 'C': ['C.f']})
    batch(work, 'l1', [('A', 'A.f'), ('A', 'A.g'), ('B', 'B.f')])
    batch(work, 'l2', [('A', 'A.f'), ('A', 'A.g'), ('C', 'C.f')])
    run(work, 'A', 'l2', 1, bridged=['A.f'], refused=['A.g'])
    run(work, 'B', 'l1', 0, bridged=['B.f'])
    run(work, 'C', 'l2', 0, bridged=['C.f'])
    code, records, text = measure(root)
    assert code == 0, f'exit {code}: {text}'
    assert len(records) == 4, records
    assert records[('A', 'A.g')][0] == 'refused', records
    # A.f is checked in a run that refused A.g: certify wrote no module.
    assert records[('A', 'A.f')][0] == 'checked', records
    assert '4 requests, 2 bridged, 0 lean only (not exported), 1 checked (not published), 1 ' \
        'refused, 0 failed' in text, text
    # A second batch that requests other rows of A (one more row) at the same fingerprint.
    batch(work, 'l2', [('A', 'A.f'), ('A', 'A.g'), ('A', 'A.k'), ('C', 'C.f')])
    code, records, text = measure(root)
    assert code == 1, f'exit {code}'
    for f in ('A.f', 'A.g'):
        outcome, reason = records[('A', f)]
        assert outcome == 'failed' and 'overlap rejected' in reason, (f, outcome, reason)


def refusal_and_failure(root):
    out, work = os.path.join(root, 'out'), os.path.join(root, 'work')
    corpus(out, {'A': ['A.f'], 'B': ['B.f', 'B.g'], 'C': ['C.f']})
    batch(work, 'l1', [('A', 'A.f'), ('B', 'B.f'), ('B', 'B.g'), ('C', 'C.f')])
    run(work, 'A', 'l1', 1, refused=['A.f'])
    run(work, 'B', 'l1', 124, bridged=['B.f'])
    run(work, 'C', 'l1', 1, bridged=['C.f'], extra=[
        'certify --bridge: in the module written from the .olean of C: an axiom; '
        'BridgeCertify.C is not written'])
    code, records, text = measure(root)
    assert code == 1, f'exit {code}'
    outcome, reason = records[('A', 'A.f')]
    assert outcome == 'refused' and summary.classify('A.f', reason)[0] == \
        'no total: the result type depends on the parameters', (outcome, reason)
    for key in (('B', 'B.f'), ('B', 'B.g')):
        outcome, reason = records[key]
        assert outcome == 'failed' and 'certify exit 124 (the cap)' in reason, (key, records[key])
    outcome, reason = records[('C', 'C.f')]
    assert outcome == 'failed' and 'certify exit 1 with 0 refused' in reason, (outcome, reason)
    # Without the runs of B and C the measure is complete: a refusal is not a failure.
    for module in ('B', 'C'):
        for suffix in ('log', 'exit'):
            os.remove(os.path.join(work, 'log', f'{module}.{suffix}'))
    batch(work, 'l1', [('A', 'A.f')])
    code, records, text = measure(root)
    assert code == 0 and records[('A', 'A.f')][0] == 'refused', (code, records, text)


def publication(root):
    """`bridged` is a request of a run that published its module (the line
    `wrote ...` with its file); a request checked in a run that refused another one and wrote no
    module is `checked`; exit 0 without the line, the line without its file, and a module with
    no exit record, fail their requests. A run that refused one request and
    published the module of the others (exit 1 and the line `wrote ...` with its file) bridges
    them (F), and the line without its file fails the run at exit 1 too (G)."""
    out, work = os.path.join(root, 'out'), os.path.join(root, 'work')
    corpus(out, {'A': ['A.f'], 'B': ['B.f', 'B.g'], 'C': ['C.f'], 'D': ['D.f'], 'E': ['E.f'],
                 'F': ['F.f', 'F.g'], 'G': ['G.f', 'G.g']})
    batch(work, 'l1', [('A', 'A.f'), ('B', 'B.f'), ('B', 'B.g'), ('C', 'C.f'), ('D', 'D.f'),
                       ('E', 'E.f'), ('F', 'F.f'), ('F', 'F.g'), ('G', 'G.f'), ('G', 'G.g')])
    run(work, 'A', 'l1', 0, bridged=['A.f'])
    run(work, 'B', 'l1', 1, bridged=['B.f'], refused=['B.g'], extra=[
        'certify --bridge: 1 of the 2 requests refused; BridgeCertify.B is not written'])
    run(work, 'C', 'l1', 0, bridged=['C.f'], published=False)
    run(work, 'D', 'l1', 0, bridged=['D.f'], published='no file')
    run(work, 'E', 'l1', 0, bridged=['E.f'])
    os.remove(os.path.join(work, 'log', 'E.exit'))
    run(work, 'F', 'l1', 1, bridged=['F.f'], refused=['F.g'], published=True, extra=[
        'certify --bridge: 1 of the 2 requests refused; BridgeCertify.F is written with the 1 '
        'bridged ones'])
    run(work, 'G', 'l1', 1, bridged=['G.f'], refused=['G.g'], published='no file')
    code, records, text = measure(root)
    assert code == 1, f'exit {code}: {text}'
    assert records[('A', 'A.f')][0] == 'bridged', records
    assert records[('B', 'B.f')][0] == 'checked' and 'not published' in records[('B', 'B.f')][1], \
        records
    assert records[('B', 'B.g')][0] == 'refused', records
    outcome, reason = records[('C', 'C.f')]
    assert outcome == 'failed' and 'without the line `wrote' in reason, (outcome, reason)
    outcome, reason = records[('D', 'D.f')]
    assert outcome == 'failed' and 'is not a file' in reason, (outcome, reason)
    outcome, reason = records[('E', 'E.f')]
    assert outcome == 'failed' and 'no exit record' in reason, (outcome, reason)
    assert records[('F', 'F.f')][0] == 'bridged', records
    assert records[('F', 'F.g')][0] == 'refused', records
    for f in ('G.f', 'G.g'):
        outcome, reason = records[('G', f)]
        assert outcome == 'failed' and 'is not a file' in reason, (f, outcome, reason)
    assert '10 requests, 2 bridged, 0 lean only (not exported), 1 checked (not published), 2 ' \
        'refused, 5 failed' in text, text
    # Without C, D, E and G the measure is complete: a checked request is not a failure.
    batch(work, 'l1', [('A', 'A.f'), ('B', 'B.f'), ('B', 'B.g'), ('F', 'F.f'), ('F', 'F.g')])
    code, records, text = measure(root)
    assert code == 0, (code, records, text)


def classes(root):
    """The older and the current refusals of certify (the current one accepts a tagged Nat result)
    are put in the same classes; a tagged Nat result is an argument refusal at the new text;
    the two USize refusals "no entry at the point" of batch B have their class, and
    natValue's two reasons after it their details."""
    head = 'M.f has the total M.f.codegen.total at level 3: every runtime interface; '
    old = ', not at every runtime interface with scalar arguments and a scalar result'
    new = ', not at every runtime interface with scalar arguments and a scalar or tagged Nat result'
    cases = [
        (head + 'scalar -> tagged Nat < 2^63' + old,
         ('total with a result of another representation', 'tagged Nat < 2^63')),
        (head + 'scalar -> constructor' + new,
         ('total with a result of another representation', 'constructor')),
        (head + 'Option UInt32 object, scalar -> tagged Nat < 2^63' + new,
         ('total with an argument of another representation', 'Option UInt32 object')),
        (head + 'Option UInt32 object -> scalar' + old,
         ('total with an argument of another representation', 'Option UInt32 object')),
        ('M.f.codegen.total is a total with outputs a relation, and the outputs of the total '
         'relate a result to True, not to one Clight value of a scalar',
         ('total with outputs a relation that pins no scalar (entry_runs_of_value_total)', '')),
        # The two USize refusals of batch B (RandomSeed sample05 and sample29)
        ('no entry at the point: the kernel reduces (M.f M.f.codegen.bridge.point.fst '
         'M.f.codegen.bridge.point.snd).toUInt64.toNat to Bool.rec (motive := fun x => '
         'x.Reflects (2 ^ System.Platform.numBits \u2264 Nat.succ 199) \u2192 Nat) (fun x => '
         'Nat.succ 199) (fun x => (Nat.succ 199).modCore (2 ^ System.Platform.numBits)) '
         '(decide (2 ^ System.Platform.numBits \u2264 Nat.succ 199)) \u22ef not a numeral',
         ('no entry at the point: the kernel reduces the value at the point to no numeral',
          'System.Platform.numBits')),
        ('no entry at the point: the kernel reduces (M.f M.f.codegen.bridge.point.fst '
         'M.f.codegen.bridge.point.snd).toNat to (M.f M.f.codegen.bridge.point.fst '
         'M.f.codegen.bridge.point.snd).toBitVec.toFin.1 not a numeral',
         ('no entry at the point: the kernel reduces the value at the point to no numeral',
          'a stuck projection')),
        # natValue's reasons after the kernel's (a USize result 2 ^ 32, and RandomSeed9
        # sample66)
        ('no entry at the point: the kernel reduces (M.f M.f.codegen.bridge.point).toUInt64.toNat '
         'to Bool.rec (decide (2 ^ System.Platform.numBits \u2264 4294967296)) \u22ef not a '
         'numeral, and no value with a proof is found: the reduction stops at a term that '
         'depends on the platform word size (System.Platform.numBits is opaque), with no case '
         'split on it of one value: the term 4294967296 % 2 ^ System.Platform.numBits is 0 at 32 '
         'bits and 4294967296 at 64 bits',
         ('no entry at the point: the kernel reduces the value at the point to no numeral',
          'a value that differs between 32 and 64 bits')),
        ('no entry at the point: the kernel reduces (M.f M.f.codegen.bridge.point.fst '
         'M.f.codegen.bridge.point.snd).toNat to (M.f M.f.codegen.bridge.point.fst '
         'M.f.codegen.bridge.point.snd).toBitVec.toFin.1 not a numeral, and no value with a proof '
         'is found: maximum recursion depth has been reached use `set_option maxRecDepth <num>` '
         'to increase limit',
         ('no entry at the point: the kernel reduces the value at the point to no numeral',
          'the recursion depth')),
    ]
    for reason, expected in cases:
        found = summary.classify('M.f', reason)
        assert found == expected, (reason, found)


def not_exported(root):
    """The reason of a `lean only` request names the class of its result, from its line
    `bridge f: not exported: ...` (`Bridge.add`), at the older and the current texts (the older,
    `the 64-bit result` for both classes, with the C return type)."""
    out, work = os.path.join(root, 'out'), os.path.join(root, 'work')
    corpus(out, {'A': ['A.nat', 'A.wide', 'A.old'], 'B': ['B.nat', 'B.g']})
    batch(work, 'l1', [('A', 'A.nat'), ('A', 'A.wide'), ('A', 'A.old'), ('B', 'B.nat'),
                       ('B', 'B.g')])
    tail = (', and the C return type {} is not the integer return type .int size sign attrs of '
            'the Rocq entry')
    pointer = '(LeanCodegen.CompCert.V318.Clight.CType.struct 1 { }).pointer { }'
    long = 'LeanCodegen.CompCert.V318.Clight.CType.long Signedness.unsigned { }'
    run(work, 'A', 'l1', 0, bridged=['A.nat', 'A.wide', 'A.old'], extra=[
        'bridge A.nat: not exported: the word is the low 32 bits of the tagged word lean_box(n) '
        'of the Nat result (the Clight value that the outputs of the total pin)' +
        tail.format(pointer),
        'bridge A.wide: not exported: the word is the low 32 bits of the 64-bit result (a '
        'UInt64 or USize)' + tail.format(long),
        # the older text: `the 64-bit result` at a pointer return type
        'bridge A.old: not exported: the word is the low 32 bits of the 64-bit result (the '
        'Clight value that the outputs of the total pin)' + tail.format(pointer)])
    run(work, 'B', 'l1', 1, bridged=['B.nat'], refused=['B.g'], extra=[
        'bridge B.nat: not exported: the word is the low 32 bits of the tagged word lean_box(n) '
        'of the Nat result' + tail.format(pointer),
        'certify --bridge: 1 of the 2 requests refused; BridgeCertify.B is not written'])
    code, records, text = measure(root)
    assert code == 0, (code, text)
    nat = 'not exported: a tagged Nat result (lean_box(n) at lean_object *)'
    wide = 'not exported: an unsigned long result (UInt64 or USize)'
    assert records[('A', 'A.nat')] == ('lean only', nat), records
    assert records[('A', 'A.wide')] == ('lean only', wide), records
    assert records[('A', 'A.old')] == ('lean only', nat), records
    outcome, reason = records[('B', 'B.nat')]
    assert outcome == 'checked' and reason.endswith(f' ({nat})') and \
        '64-bit' not in reason, (outcome, reason)
    assert '5 requests, 0 bridged, 3 lean only (not exported), 1 checked (not published), 1 ' \
        'refused, 0 failed' in text, text


def main():
    failed = 0
    for case in (truncated, overlap, refusal_and_failure, publication, classes, not_exported):
        with tempfile.TemporaryDirectory() as root:
            try:
                case(root)
                print(f'PASS {case.__name__}')
            except AssertionError as error:
                failed += 1
                print(f'FAIL {case.__name__}: {str(error)[:600]}')
    return 1 if failed else 0


if __name__ == '__main__':
    sys.exit(main())
