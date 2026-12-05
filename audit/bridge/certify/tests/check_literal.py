#!/usr/bin/env python3
# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Authors: Robert Joseph George
"""The check of generate.py's instance at large literals (ROWS; no Lean, no Rocq).

    check_literal.py

rocq-lean-import's `Nat` is unary, so a Rocq step that reduces the value of the point of a request
(`b.point`, the arguments of `certify --bridge`) does not finish at a large value: a run
(BridgeWide.mix at uint64:4294967298) grew to 12.0 GiB in 8 min.  The instance must not read
the point's value in any step.  On generate.py's text (`rocq_file`) of BridgeWide.mix at
uint64:4294967298 (above 2^32), BridgeWide.grow at uint32:4294967295 (below 2^32) and both
functions at small points (uint64:5, uint32:7), this checks that

- the instance is the same at every value of the point: the texts of one function at two points
  are equal once the argument text of the request is replaced by one placeholder (it occurs only
  in the comments), so whatever compiles at a small point is the same Rocq text at a large one;
- `end_to_end`'s four equations of the fields that do not depend on the argument are `eq_refl`
  of the literal constants `b.input`, `b.callee`, `b.temp` and `b.function`, each a statement
  root of the export (generate.STATEMENTS), and no bare `eq_refl` is left (a bare one makes the
  unifier, and the kernel at Qed, compare `entry_at a` with the entry at the point, which takes
  the point's value apart);
- outside comments the point `b.point` occurs exactly twice, in `entry_checked`'s statement and
  as the first argument of the joined theorem, never next to `entry_at a` in an equation.

The Rocq side (the instance compiled at uint64:4294967298 and at uint32:4294967295 by run.sh all,
in fail mode) is a separate Rocq job.  Exit 1 with the first difference.
"""

import importlib.util
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location('generate', os.path.join(HERE, '..', 'generate.py'))
generate = importlib.util.module_from_spec(spec)
spec.loader.exec_module(generate)
JOINED = 'entry_runs_arguments'
REQUESTS = [('BridgeWide', 'BridgeWide.mix', 'uint64:4294967298', 'uint64:5'),
            ('BridgeWide', 'BridgeWide.grow', 'uint32:4294967295', 'uint32:7')]


def fail(msg):
    print('check_literal: ' + msg)
    sys.exit(1)


def code(text):
    """`text` without its Rocq comments (nested `(* ... *)`)."""
    out, depth, i = [], 0, 0
    while i < len(text):
        if text.startswith('(*', i):
            depth, i = depth + 1, i + 2
        elif depth and text.startswith('*)', i):
            depth, i = depth - 1, i + 2
        else:
            if not depth:
                out.append(text[i])
            i += 1
    return ''.join(out)


checks = 0
for module, function, big, small in REQUESTS:
    B = generate.rocq(function + '.codegen.bridge')
    texts = {a: generate.rocq_file(JOINED, module, function, a) for a in (big, small)}
    for a, t in texts.items():
        if a not in t:
            fail(f'{function} at {a}: the argument text is not in the instance header')
        if a in code(t):
            fail(f'{function} at {a}: the argument text {a} occurs outside the comments')
    same = {a: t.replace(a, '@ARGUMENTS@') for a, t in texts.items()}
    if same[big] != same[small]:
        lines = [(x, y) for x, y in zip(same[big].splitlines(), same[small].splitlines()) if x != y]
        fail(f'{function}: the instance at {big} is not the one at {small}: {lines[:1]}')
    checks += 1
    c = code(texts[big])
    fields = ('input', 'callee', 'temp', 'function')
    want = ' '.join(f'(eq_refl {B}_{f})' for f in fields)
    if ' '.join(c.split()).count(want) != 1:
        fail(f'{function}: end_to_end does not pass {want} once')
    for f in fields:
        if f not in generate.STATEMENTS:
            fail(f'{function}: {f} is not a statement root of the export')
    if re.search(r'\beq_refl\s+(eq_refl|_|\))', c) or re.search(r'\(entry_at a\)\s+eq_refl\b', c):
        fail(f'{function}: a bare eq_refl is left in end_to_end')
    checks += 1
    point = re.findall(re.escape(B) + r'_point\b', c)
    if len(point) != 2:
        fail(f'{function}: {B}_point occurs {len(point)} times outside comments, not 2')
    stmt = re.search(r'Lemma entry_checked :(.*?)\.\s*Proof\.', c, re.S)
    if not stmt or f'(entry_at {B}_point)' not in stmt.group(1):
        fail(f'{function}: entry_checked is not stated at the point')
    refine = re.search(r'refine \((.*?)\)\.\s', c, re.S)
    if not refine or not ' '.join(refine.group(1).split()).startswith(f'{JOINED} (entry_at {B}_point) '):
        fail(f'{function}: the joined theorem is not applied at the point')
    if re.search(r'entry_at a\)?\s*=', c) or re.search(r'=\s*\(?entry_at ' + re.escape(B) + '_point', c):
        fail(f'{function}: an equation between entry_at a and the point')
    checks += 1
print(f'check_literal: ok, {checks} checks: BridgeWide.mix at uint64:4294967298 and uint64:5, '
      'BridgeWide.grow at uint32:4294967295 and uint32:7: one instance text at every value, the four '
      'field equations eq_refl of the literal constants, the point only in entry_checked and the '
      'joined theorem\'s first argument')
