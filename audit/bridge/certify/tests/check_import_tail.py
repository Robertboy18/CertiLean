#!/usr/bin/env python3
# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Authors: Robert Joseph George
"""The check of the tail of ImportStep.v (audit/bridge/compose/import_tail.sh)
on a scratch directory: a fixture NDJSON export and ../../rocq/ImportStep.v filled in as
compose/run.sh fills it, with the replacement files of ../../uint, ../../roots and ../../lcnf
beside it (no Lean, no Rocq).

    check_import_tail.py WORK

With no constant of ../../roots/lists.sh after the LIMITS line (Char.ofNatAux before it, and
LeanCodegen.RuntimeLimits.lean64._proof_1 at it, are the base split points), import_tail leaves
the file byte for byte as it was and sets no replacement.  With USize.size_le,
USize.toUInt64._proof_1 and UInt64.ofNatLT after it (the constants of a batch's UInt64 and USize
rows), the last import is split at exactly those three lines, from the LIMITS line on: each
file is loaded once just before its constant's line (RootEq.v, the first "@first" file of
roots_pairs, and UIntBounds.v before the first), the base
part of the file (the splits before the LIMITS line, RuntimeLimitsLean64.v) is unchanged, the
Print Assumptions of the three replacements follow the last import, and $tail_checked names the
three registered constants.  An ImportStep.v with two imports to the end, or none, is refused
(exit 1).  Exit 1 with the first difference.
"""

import json
import os
import shutil
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.normpath(os.path.join(HERE, '..', '..', '..', '..'))
FILL = {'CHAR_LINE': 'Char.ofNatAux', 'NORM_LINE': 'Nat.Internal.Linear.ExprCnstr.denote_toNormPoly',
        'MAD_LINE': 'Nat.mul_add_div._f', 'SPARSE_LINE': 'Base.sparse', 'SPARSE_END': 'Base.after',
        'LIMITS_LINE': 'LeanCodegen.RuntimeLimits.lean64._proof_1'}
BASE = list(FILL.values())
TAIL = ['USize.size_le', 'Batch.middle', 'USize.toUInt64._proof_1', 'UInt64.ofNatLT', 'Batch.last']


def fail(msg):
    print('check_import_tail: ' + msg)
    sys.exit(1)


def export(path, decls):
    """An NDJSON export with one `def` per name of `decls` in that order (the name entries first,
    as lean4export writes them before their first use); {name: line}."""
    rows, ids, at = [], {}, {}
    def name(n):
        pre = 0
        for i, part in enumerate(n.split('.')):
            key = '.'.join(n.split('.')[:i + 1])
            if key not in ids:
                ids[key] = len(ids) + 1
                rows.append(json.dumps({'in': ids[key], 'str': {'pre': pre, 'str': part}}))
            pre = ids[key]
        return pre
    for n in decls:
        i = name(n)
        rows.append(json.dumps({'def': {'name': i, 'levelParams': [], 'type': 0, 'value': 0,
                                        'hints': 'opaque', 'safety': 'safe', 'all': [i]}}))
        at[n] = len(rows)
    with open(path, 'w') as f:
        f.write('\n'.join(rows) + '\n')
    return at


def filled(work, at):
    text = open(os.path.join(ROOT, 'audit/bridge/rocq/ImportStep.v')).read()
    for key, n in FILL.items():
        text = text.replace('@%s@' % key, str(at[n]))
    path = os.path.join(work, 'ImportStep.v')
    with open(path, 'w') as f:
        f.write(text)
    return path, text


def import_tail(work):
    script = ('. audit/bridge/compose/import_tail.sh; import_tail "$1/out/step.ndjson" "$1/ImportStep.v"; '
              'rc=$?; echo "CHECKED $tail_checked"; echo "AT $(printf %s "$tail_at" | tr "\\n" ";")"; exit $rc')
    p = subprocess.run(['sh', '-c', script, 'sh', work], cwd=ROOT, capture_output=True, text=True)
    out = p.stdout.splitlines()
    checked = next((l[8:].split() for l in out if l.startswith('CHECKED ')), None)
    points = next((l[3:] for l in out if l.startswith('AT ')), None)
    return p.returncode, checked, points, p.stdout + p.stderr


def case(work, decls):
    shutil.rmtree(work, ignore_errors=True)
    os.makedirs(os.path.join(work, 'out'))
    for d in ('uint', 'roots', 'lcnf'):
        for f in os.listdir(os.path.join(ROOT, 'audit/bridge', d)):
            if f.endswith('.v'):
                shutil.copy(os.path.join(ROOT, 'audit/bridge', d, f), work)
    at = export(os.path.join(work, 'out', 'step.ndjson'), decls)
    path, text = filled(work, at)
    return at, path, text


def main():
    work = sys.argv[1]
    # 1. the base export: nothing after the LIMITS line is in lists.sh
    at, path, text = case(os.path.join(work, 'base'), ['Init.a'] + BASE + ['Batch.first', 'Batch.last'])
    rc, checked, points, log = import_tail(os.path.join(work, 'base'))
    if rc != 0 or checked != [] or points != '':
        fail('base export: exit %d, replacements %s, split points %r\n%s' % (rc, checked, points, log))
    if open(path).read() != text:
        fail('base export: ImportStep.v changed')
    # 2. a batch export with three constants of lists.sh after the LIMITS line
    at, path, text = case(os.path.join(work, 'batch'), ['Init.a'] + BASE + TAIL)
    rc, checked, points, log = import_tail(os.path.join(work, 'batch'))
    want = {'USize_size_le_checked', 'USize_toUInt64__proof_1_checked', 'UInt64_ofNatLT_checked'}
    if rc != 0 or checked is None or sorted(checked) != sorted(want):
        fail('batch export: exit %d, replacements %s\n%s' % (rc, checked, log))
    want_points = ';'.join('%s %d' % (n, at[n]) for n in ('USize.size_le', 'USize.toUInt64._proof_1',
                                                          'UInt64.ofNatLT'))
    if points != want_points:
        fail('batch export: split points %r, not %r' % (points, want_points))
    rel = '"out/step.ndjson"'
    limits, l1, l2, l3 = (at[n] for n in (FILL['LIMITS_LINE'], 'USize.size_le',
                                         'USize.toUInt64._proof_1', 'UInt64.ofNatLT'))
    # RootEq.v: roots_pairs' first "@first" file (roots/lists.sh), loaded before the first replacement
    tail = ['Lean Import %s %d %d.' % (rel, limits, l1), 'Load "RootEq.v".', 'Load "UIntBounds.v".',
            'Load "USizeSizeLe.v".',
            'Lean Import %s %d %d.' % (rel, l1, l2), 'Load "USizeToUInt64.v".',
            'Lean Import %s %d %d.' % (rel, l2, l3), 'Load "UInt64OfNatLT.v".',
            'Lean Import %s %d.' % (rel, l3), 'Print Assumptions USize_size_le_checked.',
            'Print Assumptions USize_toUInt64__proof_1_checked.', 'Print Assumptions UInt64_ofNatLT_checked.']
    old = text.split('\n')
    last = old.index('Lean Import %s %d.' % (rel, limits))
    new = open(path).read().split('\n')
    if new != old[:last] + tail + old[last + 1:]:
        fail('batch export: ImportStep.v is not the base file with the last import split at %d, %d '
             'and %d:\n%s' % (l1, l2, l3, '\n'.join(new)))
    # 3. an ImportStep.v with two imports to the end, or none, is refused
    for label, edit in (('two', lambda t: t + 'Lean Import %s %d.\n' % (rel, limits)),
                        ('no', lambda t: t.replace('Lean Import %s %d.' % (rel, limits), ''))):
        at, path, text = case(os.path.join(work, label), ['Init.a'] + BASE + TAIL)
        with open(path, 'w') as f:
            f.write(edit(text))
        rc, checked, points, log = import_tail(os.path.join(work, label))
        if rc == 0 or 'expected one import to the end of the export' not in log:
            fail('%s imports to the end: exit %d\n%s' % (label, rc, log))
    print('check_import_tail: ok (base export unchanged; batch export split at USize.size_le, '
          'USize.toUInt64._proof_1 and UInt64.ofNatLT after the LIMITS line; two or no last imports refused)')


if __name__ == '__main__':
    main()
