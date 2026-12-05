#!/usr/bin/env python3
# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Authors: Robert Joseph George
"""The check of the release batch's generator and summary (audit/bridge/certify/rows.py)
on a scratch work directory in the layout of rows.sh (no Lean, no Rocq).

    check_rows.py WORK

`rows.py select` keeps exactly the in-scope bridged rows of requests.tsv, at their POINT lines
(an out-of-scope bridged row, an in-scope lean-only or refused row and a row with the point `?`
are not requested).  `rows.py summary` gives each in-scope row its first failing stage: certify
--bridge (with summary.py's class), export (no entries.txt line; the failed stage named; or the
row's instance in refused.tsv, with its class and detail), front end (c5.sh did not reach the
row), c5 instance (a failed row), release (a failed application), and `compiled` only for a row
whose release.txt application is `<name> (...) checked:`; a failed compose stage makes every
bridged row not in refused.tsv refused at export; `rows.py c4` refuses at c4 the
row whose module failed c4.sh (with its reason) and keeps the others, and fails at a failed module
that is not a certify row's or without c4.sh's failed.txt; one count line per module and the total name N
of M.  `rows.py refusal` counts the unlisted assumptions of a check_assumptions.py output by kind
(a flag wrapped after `unsafe` as its own kind), groups them by name family and prefix, names the
class `needs unsafe-hierarchy import flags` when they are all unsafe-hierarchy flags and
`assumptions` when one is of another kind, and exits 1 on an output without one.
generate.py's compose.sh, its assumption loop run on stub Rocq logs with the real
check_assumptions.py and trusted list: with CERTIFY_REFUSED it refuses the failing instance (its
rows.py refusal line in the file), checks the other and exits 0; without, it fails at the failing
instance (option (b)).  `rows.py must` writes only the must-pass rows that
are rows of the table and `rows.py kept` fails at a must-pass row of the batch that is not
compiled (not at one outside the batch), both exit 2 at a malformed list, the committed list
measure/must-pass.txt parses, and rows.sh calls both.  rows.sh's ROWS_ONLY block, run
by sh on a scratch requests.txt and measure/requests.tsv, keeps exactly the listed rows in both (the
full requests.tsv as requests-full.tsv) and names a listed row that select did not give; rows.sh
passes ROOTS_AUTO, its line run on that requests.txt, the listed functions comma-separated, to
compose.sh.  rows.sh's ROWS_REQUESTS mode: `rows.py requests` prints
the triples of a request file without its comments and exits 2 at a line that is not three fields,
at a row given twice and at a file without a request; `rows.py requested` writes requests.tsv from
the certify logs (bridged at a published module, refused with summary.py's class, checked without
a published module, failed without a line or without a log), all `requested`, and the summary
counts them as requested rows; rows.sh exits 2 before it makes the copy with modules beside the
file, at a malformed file and with ROWS_ONLY, and runs measure and select only without the file.
Exit 1 with the first difference.
"""

import os
import shlex
import subprocess
import sys

ROWS = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'rows.py')
REPO = os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(ROWS))))
M = 'Batch.Mod'
TWO = 'Batch.Two'


def write(path, text):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, 'w') as f:
        f.write(text)


def run(*args):
    p = subprocess.run([sys.executable, ROWS] + list(args), capture_output=True, text=True)
    return p.returncode, p.stdout


def fixture(work, compose_rc=0):
    measure = os.path.join(work, 'measure')
    certify = os.path.join(work, 'certify')
    names = ['ok', 'nofront', 'c5fail', 'relfail', 'noentry', 'lean', 'refused', 'out', 'nopoint', 'asm']
    tsv = []
    for n in names:
        outcome = {'lean': 'lean only', 'refused': 'refused'}.get(n, 'bridged')
        cls = 'a parameter or result type' if n == 'refused' else ''
        scope = '-' if n == 'out' else 'in scope'
        reason = 'not exported: an unsigned long result (UInt64 or USize)' if n == 'lean' else f'reason of {n}'
        tsv.append('\t'.join([M, f'{M}.{n}', scope, outcome, cls, reason]))
    tsv.append('\t'.join([TWO, f'{TWO}.two', 'in scope', 'bridged', '', 'reason of two']))
    write(os.path.join(measure, 'requests.tsv'), '\n'.join(tsv) + '\n')
    write(os.path.join(measure, 'points-abc.tsv'), ''.join(
        f'POINT\t{M}\t{M}.{n}\t{"?" if n == "nopoint" else "uint8:0"}\n' for n in names) +
        f'POINT\t{TWO}\t{TWO}.two\tuint8:0\n')
    entries = ['ok', 'nofront', 'c5fail', 'relfail', 'asm']
    write(os.path.join(certify, 'entries.txt'), ''.join(
        f'{M} {M}.{n} BridgeCertifyEntry.Certify{i}_{n} f() 1\n' for i, n in enumerate(entries, 1)))
    # compose.sh's CERTIFY_REFUSED file (rows.sh: refused.tsv next to stages.txt): the instance of
    # `asm` refused at its assumption check
    write(os.path.join(work, 'refused.tsv'), 'Certify5_asm\tassumptions\t2 of 9 assumptions not in x: 2 k\n')
    stages = ['measure 1 10', 'select 0 0', 'certify 0 5', 'generate 0 1', f'compose {compose_rc} 9']
    if compose_rc == 0:
        stages += ['table 0 0', 'c0 0 3', 'c4 0 4', 'c5 1 5', 'release 3 6']
    write(os.path.join(work, 'stages.txt'), '\n'.join(stages) + '\n')
    write(os.path.join(work, 'c5.log'), ''.join([
        f'c5 table: certify row 1 ({M}, {M}.ok): not must-pass: covered: Compiled.v\n',
        f'c5 table: certify row 2 ({M}, {M}.nofront): not must-pass: not reached: no build/frontend/c/X.c\n',
        f'c5 table: certify row 3 ({M}, {M}.c5fail): not must-pass: failed (c5.sh exit 1, o): tags: FAIL\n',
        f'c5 table: certify row 4 ({M}, {M}.relfail): not must-pass: covered: Compiled.v\n']))
    # release.py's application text: the name, the parenthesis once the file is the generated
    # one (which names the five checks and `runs`, and may say `checked`), then checked or fails
    paren = ('(FrontendEntry.entry_compiled at t_entry_check, t_chain, t_tags, t_rn, t_noext of E.v; '
             'hypotheses runs (Box Bridge.ImportStep.BridgeCertifyEntry_S_Runs, bound to '
             'BridgeCertifyEntry.S_runs) and compiles only)')
    write(os.path.join(work, 'release.txt'), ''.join([
        f'release row 1 S1 ({M} {M}.ok, 1): conditional theorem checked; runs: r (checked: x); '
        f'application: Release.ReleaseR1.t_release {paren} checked: its .vo not older than its 3 '
        f'inputs; 110 assumptions; assembly theorem: conditional: open premises: Box Runs\n',
        f'release row 4 S4 ({M} {M}.relfail, 1): conditional theorem checked; runs: r; application: '
        f'Release.ReleaseR4.t_release {paren} fails: R4.v does not compile (t_release checked: no); '
        f'assembly theorem: a\n']))
    return measure, certify


def generated(work):
    """generate.py's compose.sh at a name with a quote (`Bool.and'`, the batch): the
    shell reads each Lean name of its lists as one word, and the file parses (`sh -n`); a name of
    letters, digits and `._` is written as it is (the 14 default rows' text is unchanged)."""
    problems = []
    os.makedirs(os.path.join(work, 'log'), exist_ok=True)
    requests = [('Init.Data.Bool', "Bool.and'", 'uint8:0,uint8:0'),
                ('LeanCodegen.EndToEnd.Examples', 'LeanCodegen.EndToEnd.Examples.answer', 'uint32:3')]
    for module, function, _ in requests:
        tag = ''.join(c if c.isalnum() and c.isascii() else '_%x_' % ord(c) for c in module)
        write(os.path.join(work, 'log', f'certify-{tag}.log'),
              f'bridge {function}: every argument of X\nbridge {function}: entry f() 0: x\n'
              f'bridge {function}: tier 1: y\n')
    generate = os.path.join(os.path.dirname(ROWS), 'generate.py')
    p = subprocess.run([sys.executable, generate, work, 'entry_runs_arguments'] +
                       [x for r in requests for x in r], capture_output=True, text=True)
    if p.returncode != 0:
        return [f'generate.py: exit {p.returncode}: {p.stderr[-300:]}']
    compose = os.path.join(work, 'compose.sh')
    text = open(compose).read()
    if subprocess.run(['sh', '-n', compose], capture_output=True).returncode != 0:
        problems.append('compose.sh does not parse (sh -n)')
    loops = [line for line in text.splitlines() if line.startswith('for c in ') and 'Bool.and' in line]
    if len(loops) != 2:
        problems.append(f'compose.sh: {len(loops)} lists of the export check with Bool.and\', not 2')
    for line in loops:
        out = subprocess.run(['sh', '-c', line + ' printf "%s\\n" "$c"; done'],
                             capture_output=True, text=True).stdout.split('\n')
        if not any(w.startswith("Bool.and'.codegen.") for w in out) or \
                not any(w.startswith('LeanCodegen.EndToEnd.Examples.answer.codegen.') for w in out):
            problems.append(f'compose.sh: the shell reads the list {line[:120]!r} as {out[:4]}')
    if ' LeanCodegen.EndToEnd.Examples.answer.codegen.bridge.Runs ' not in text:
        problems.append('compose.sh: a name of letters, digits and dots is not written as it is')
    return problems + assumption_loop(os.path.join(work, 'loop'), compose)


def c4_split(work):
    """rows.py c4 and the summary after a c4.sh failure: a certify row's module
    that failed c4 is refused at front end, class c4, with its reason, the others go on (`c4-rows
    0`); a failed module that is not a certify row's, an empty failed.txt or none fails the split, and a c4
    failure without `c4-rows` refuses every bridged row at c4, as before."""
    problems = []
    measure, certify = fixture(work)
    write(os.path.join(work, 'certify-runs.txt'), ''.join(
        f'Certify{i}_{n} 1 {M} {M}.{n} f()\n' for i, n in enumerate(['ok', 'nofront', 'c5fail', 'relfail'], 1)))
    table = os.path.join(work, 'table.txt')
    rows = ''.join(f'{M} {M}.{n} BridgeCertifyEntry.Certify{i}_{n} f() 1\n'
                   for i, n in enumerate(['ok', 'nofront', 'c5fail', 'relfail'], 1))
    write(table, rows)
    why = 'CompareCertify3_c5failWrap.v: does not compile (see x); CompareCertify3_c5failWrap.v line 54: Error: Stack overflow.'
    write(os.path.join(work, 'failed.txt'), f'Certify3_c5failWrap\t{why}\n')
    out = os.path.join(work, 'c4-failed.tsv')
    rc, _ = run('c4', os.path.join(work, 'failed.txt'), os.path.join(work, 'certify-runs.txt'), table, out)
    kept = [line.split()[1] for line in open(table)]
    if rc != 0 or open(out).read() != f'Certify3_c5fail\t{why}\n' or kept != [f'{M}.ok', f'{M}.nofront', f'{M}.relfail']:
        problems.append(f'rows.py c4: exit {rc}, out {open(out).read()!r}, table {kept}')
    for bad, name in [('ToneOf\tToneOf.v: does not compile\n', 'a module of c4.sh'), ('-\tc4.py table failed\n', 'c4.py table'),
                      ('', 'an empty failed.txt')]:
        write(os.path.join(work, 'bad.txt'), bad)
        write(table, rows)
        rc, _ = run('c4', os.path.join(work, 'bad.txt'), os.path.join(work, 'certify-runs.txt'), table,
                    os.path.join(work, 'bad.tsv'))
        if rc != 1 or open(table).read() != rows or os.path.exists(os.path.join(work, 'bad.tsv')):
            problems.append(f'rows.py c4 at {name}: exit {rc}, not 1 with the table kept')
    rc, _ = run('c4', os.path.join(work, 'none.txt'), os.path.join(work, 'certify-runs.txt'), table, os.path.join(work, 'n.tsv'))
    if rc != 1:
        problems.append(f'rows.py c4 without failed.txt: exit {rc}, not 1')
    for split, want in [(True, {'ok': ('compiled', 'release', ''), 'c5fail': ('refused', 'front end', 'c4'),
                                'relfail': ('refused', 'release', 'conditional theorem checked')}),
                        (False, {'ok': ('refused', 'front end', 'c4'), 'c5fail': ('refused', 'front end', 'c4'),
                                 'relfail': ('refused', 'front end', 'c4')})]:
        st = open(os.path.join(work, 'stages.txt')).read().replace('c4 0 4', 'c4 1 4' + ('\nc4-rows 0 0' if split else ''))
        write(os.path.join(work, 'stages.txt'), st)
        if not split:
            os.remove(out)
        run('summary', measure, certify, os.path.join(work, 'stages.txt'), os.path.join(work, 'c5.log'),
            os.path.join(work, 'release.txt'), os.path.join(work, 'rows.tsv'))
        got = {}
        for line in open(os.path.join(work, 'rows.tsv')):
            p = line.rstrip('\n').split('\t')
            got[p[1].rsplit('.', 1)[-1]] = (p[2], p[3], p[4], p[5])
        if any(got.get(k, ())[:3] != v for k, v in want.items()) or \
                (split and got['c5fail'][3] != f'Certify3_c5fail: {why}'[:300]):
            problems.append(f'summary after c4 exit 1 ({"split" if split else "not split"}): {got}')
        write(os.path.join(work, 'stages.txt'), st.replace('\nc4-rows 0 0', '').replace('c4 1 4', 'c4 0 4'))
    return problems


def refusal(work):
    """rows.py refusal on a check_assumptions.py output in fail mode: two kinds (a flag wrapped
    after `unsafe` apart), the families of an inductive with its constructor and instance
    flags, the prefixes, and the alias lines left out; the class `needs unsafe-hierarchy import
    flags` when every unlisted line is an unsafe-hierarchy flag, `assumptions` when one is
    not; exit 1 on an output with 0 unlisted."""
    problems = []
    failed = os.path.join(work, 'assumptions-failed.txt')
    write(failed, 'log/PA_C.log: 10 assumptions, 4 not in /x/audit/bridge/compose/trusted-assumptions.txt (1 import flags'
                  ' under a module alias, each Located as syntactically equal to a listed flag)\n'
                  '  External.L.Foo@unsafe-hierarchy\n  ImportStep.Foo_mk@unsafe-hierarchy\n'
                  '  ImportStep.Bar_inst1@unsafe-hierarchy\n'
                  '  unparsed line: ImportStep.Bar_mk_inst1 relies on an unsafe\n'
                  '  alias External.L.True@definitional-UIP = ImportStep.True@definitional-UIP (Locate: x)\n')
    rc, out = run('refusal', failed)
    want = ('needs unsafe-hierarchy import flags\t4 of 10 assumptions not in compose/trusted-assumptions.txt: '
            '3 unsafe-hierarchy, 1 unsafe-hierarchy, wrapped; 2 name families: Bar Foo; under ImportStep 3, '
            'External.L 1\n')
    if rc != 0 or out != want:
        problems.append(f'refusal: exit {rc}, {out!r}, not {want!r}')
    mixed = os.path.join(work, 'assumptions-mixed.txt')
    write(mixed, 'log/PA_E.log: 8 assumptions, 2 not in /x/audit/bridge/compose/trusted-assumptions.txt (0 import flags'
                 ' under a module alias, each Located as syntactically equal to a listed flag)\n'
                 '  ImportStep.Std_Refl@unsafe-hierarchy\n  ImportStep.HEq_inst1@definitional-UIP\n')
    rc, out = run('refusal', mixed)
    want = ('assumptions\t2 of 8 assumptions not in compose/trusted-assumptions.txt: 1 unsafe-hierarchy, '
            '1 definitional-UIP; 2 name families: HEq Std_Refl; under ImportStep 2\n')
    if rc != 0 or out != want:
        problems.append(f'refusal of a flag of another kind: exit {rc}, {out!r}, not {want!r}')
    clean = os.path.join(work, 'assumptions-clean.txt')
    write(clean, 'log/PA_D.log: 9 assumptions, 0 not in /x/trusted-assumptions.txt (0 import flags under a module alias, '
                 'each Located as syntactically equal to a listed flag)\n')
    rc, out = run('refusal', clean)
    if rc != 1 or out:
        problems.append(f'refusal of a passed check: exit {rc}, {out!r}, not exit 1 and no output')
    return problems


def assumption_loop(work, compose):
    """The assumption loop of compose.sh (from its CERTIFY_REFUSED line to the end) run on stub
    Rocq logs: Certify1_and_ with an assumption of the list, Certify2_answer with two unlisted
    flags; `rocq` is a shell function that prints the stub log of a PA file, and `root` is this
    repository (compose.sh sets it at its start; the loop's three script paths go through it
   )."""
    problems = []
    text = open(compose).read()
    start = text.find('[ -z "${CERTIFY_REFUSED-}" ]')
    if start < 0:
        return ['compose.sh: no CERTIFY_REFUSED line']
    stub = ('rocq() { for a; do l=$a; done; case $l in PA_*) cat "stub/${l%.v}.log" ;; esac; }\n'
            f'root={shlex.quote(REPO)}\nn=1\n')
    write(os.path.join(work, 'loop.sh'), stub + text[start:])
    for c in ('Certify1_and_', 'Certify2_answer'):
        write(os.path.join(work, 'log', f'{c}.log'), f'end_to_end\n     : Box {c}\n')
    write(os.path.join(work, 'stub', 'PA_Certify1_and_.log'),
          'Axioms:\nImportStep.propext : forall a b : Prop, (a <-> b) -> a = b\n')
    write(os.path.join(work, 'stub', 'PA_Certify2_answer.log'),
          'Axioms:\nImportStep.propext : forall a b : Prop, (a <-> b) -> a = b\n'
          'ImportStep.Std_Refl relies on an unsafe hierarchy.\n'
          'ImportStep.Std_Refl_mk relies on an unsafe hierarchy.\n')
    refused = os.path.join(work, 'refused.tsv')
    write(refused, 'a line of an earlier run\n')
    p = subprocess.run(['sh', 'loop.sh'], cwd=work, capture_output=True, text=True,
                       env=dict(os.environ, CERTIFY_REFUSED=refused))
    want = ('Certify2_answer\tneeds unsafe-hierarchy import flags\t2 of 3 assumptions not in '
            'compose/trusted-assumptions.txt: 2 unsafe-hierarchy; 1 name families: Std_Refl; under ImportStep 2\n')
    if p.returncode != 0 or open(refused).read() != want or \
            'certify bridge: 1 of 2 instances' not in p.stdout or \
            'assumption check (fail) Certify1_and_.end_to_end: log/PA_Certify1_and_.log: 1 assumptions, 0 not in' \
            not in p.stdout:
        problems.append(f'compose.sh with CERTIFY_REFUSED: exit {p.returncode}, refused {open(refused).read()!r}, '
                        f'output {p.stdout[-600:]!r} {p.stderr[-300:]!r}')
    env = {k: v for k, v in os.environ.items() if k != 'CERTIFY_REFUSED'}
    p = subprocess.run(['sh', 'loop.sh'], cwd=work, capture_output=True, text=True, env=env)
    if p.returncode != 1 or 'assumption check: FAILED at Certify2_answer.end_to_end' not in p.stdout:
        problems.append(f'compose.sh without CERTIFY_REFUSED: exit {p.returncode}, output {p.stdout[-300:]!r}')
    return problems


def must_list(work):
    """rows.py must and kept and their place in rows.sh."""
    problems = []
    listed = os.path.join(work, 'must-pass.txt')
    write(listed, f'# comment\n{M} {M}.a\n{M} {M}.b\n\n{TWO} {TWO}.c\n')
    table = os.path.join(work, 'entries.txt')
    write(table, f'{M} {M}.a BridgeCertifyEntry.Certify1_a e 1\n{M} {M}.z BridgeCertifyEntry.Certify3_z e 0\n')
    out = os.path.join(work, 'c5-must.txt')
    rc, text = run('must', listed, table, out)
    if rc != 0 or open(out).read() != f'{M} {M}.a\n' or '1 of the 3 rows' not in text:
        problems.append(f'must: exit {rc}, {open(out).read() if os.path.exists(out) else "no file"!r}, {text!r}')
    rc, text = run('must', listed, os.path.join(work, 'none.txt'), out)
    if rc != 0 or open(out).read() != '':
        problems.append(f'must without a table: exit {rc}, {open(out).read()!r}')
    tsv = os.path.join(work, 'rows.tsv')
    row = lambda f, res: '\t'.join([M, f'{M}.{f}', res, 'release' if res == 'compiled' else 'export',
                                     '' if res == 'compiled' else 'assumptions', 'd', '-', '-', '-']) + '\n'
    write(tsv, row('a', 'compiled') + row('b', 'refused') + row('z', 'refused'))
    rc, text = run('kept', listed, tsv)
    if rc != 1 or f'FAIL: must-pass row ({M}, {M}.b)' not in text or f'{M}.a)' in text or f'{TWO}.c' in text \
            or '2 of the 3 rows' not in text:
        problems.append(f'kept at a refused must-pass row: exit {rc}, {text!r}')
    write(tsv, row('a', 'compiled') + row('b', 'compiled') + row('z', 'refused'))
    rc, text = run('kept', listed, tsv)
    if rc != 0 or '2 compiled, 0 not' not in text:
        problems.append(f'kept at compiled must-pass rows: exit {rc}, {text!r}')
    write(listed, f'{M} {M}.a extra\n')
    for args in (('must', listed, table, out), ('kept', listed, tsv), ('kept', os.path.join(work, 'no-list'), tsv)):
        rc, text = run(*args)
        if rc != 2:
            problems.append(f'{args[0]} at a malformed or missing list: exit {rc}, not 2')
    here = os.path.dirname(ROWS)
    committed = os.path.join(here, 'measure', 'must-pass.txt')
    write(tsv, '')
    rc, text = run('kept', committed, tsv)
    if rc != 0 or ' rows of this batch' not in text:
        problems.append(f'the committed {committed} does not parse: exit {rc}, {text!r}')
    sh = open(os.path.join(here, 'rows.sh')).read()
    for want in ('rows.py must audit/bridge/certify/measure/must-pass.txt audit/bridge/certify/entries.txt \\\n'
                 '  "$w/must-pass.txt" || finish 1\nc5() {',
                 'C5_MUST_LIST=$w/must-pass.txt',
                 '  summary\n  python3 audit/bridge/certify/rows.py kept audit/bridge/certify/measure/must-pass.txt '
                 '"$w/rows.tsv" || set -- 1\n'):
        if want not in sh:
            problems.append(f'rows.sh does not have {want!r}')
    if ': > "$w/must-pass.txt"' in sh:
        problems.append('rows.sh still writes an empty must-pass list')
    return problems


def only_and_auto(work):
    """rows.sh's ROWS_ONLY block and its ROOTS_AUTO line, run by sh in WORK."""
    problems = []
    sh = open(os.path.join(os.path.dirname(ROWS), 'rows.sh')).read()
    start, end = sh.find('if [ -n "$only" ]; then\n'), sh.find('\nfi\n', sh.find('if [ -n "$only" ]; then\n'))
    auto = [line for line in sh.splitlines() if line.startswith('roots_auto=')]
    if start < 0 or end < 0 or len(auto) != 1:
        return [f'rows.sh: ROWS_ONLY block at {start}-{end}, {len(auto)} roots_auto lines, not one each']
    w = os.path.join(work, 'w')
    write(os.path.join(w, 'requests.txt'), f'{M} {M}.a uint8:0\n{M} {M}.b uint8:0,usize:0\n{TWO} {TWO}.c uint16:0\n')
    full = ''.join('\t'.join([mod, f'{mod}.{n}', 'in scope', 'bridged', '', 'r']) + '\n'
                   for mod, n in ((M, 'a'), (M, 'b'), (M, 'z'), (TWO, 'c')))
    write(os.path.join(w, 'measure', 'requests.tsv'), full)
    only = os.path.join(work, 'only.txt')
    write(only, f'# comment\n{M} {M}.b\n{TWO} {TWO}.c\n{M} {M}.none\n')
    p = subprocess.run(['sh', '-c', sh[start:end + 4] + auto[0] + '\necho "ROOTS $roots_auto"\n'],
                       cwd=work, capture_output=True, text=True, env=dict(os.environ, only=only, w='w'))
    got = open(os.path.join(w, 'requests.txt')).read()
    tsv = open(os.path.join(w, 'measure', 'requests.tsv')).read()
    if p.returncode != 0 or got != f'{M} {M}.b uint8:0,usize:0\n{TWO} {TWO}.c uint16:0\n':
        problems.append(f'ROWS_ONLY: exit {p.returncode}, requests.txt {got!r}, {p.stderr[-300:]!r}')
    if tsv != ''.join(l + '\n' for l in full.splitlines() if f'{M}.b\t' in l or f'{TWO}.c\t' in l) or \
            open(os.path.join(w, 'measure', 'requests-full.tsv')).read() != full:
        problems.append(f'ROWS_ONLY: measure/requests.tsv {tsv!r}')
    if f'({M}, {M}.none) is no in-scope bridged row of select' not in p.stdout or \
            '2 of the 3 selected rows, 2 rows of measure/requests.tsv kept' not in p.stdout:
        problems.append(f'ROWS_ONLY: output {p.stdout!r}')
    if f'ROOTS {M}.b,{TWO}.c\n' not in p.stdout:
        problems.append(f'ROOTS_AUTO: {p.stdout!r}')
    if 'ROOTS_AUTO="$roots_auto" \\\n  sh build/bridge/certify/compose.sh' not in sh:
        problems.append('rows.sh: the compose stage does not pass ROOTS_AUTO="$roots_auto"')
    return problems


def requests_mode(work):
    """rows.py requests and requested, and rows.sh's ROWS_REQUESTS checks."""
    problems = []
    three = 'Batch.Three'
    good = os.path.join(work, 'good.txt')
    write(good, f'# the rows\n{M} {M}.a uint8:1,uint8:5\n\n{M} {M}.b -\n{M} {M}.c uint8:0\n'
                f'{TWO} {TWO}.d uint8:0\n{three} {three}.e uint8:0\n')
    rc, out = run('requests', good)
    want = (f'{M} {M}.a uint8:1,uint8:5\n{M} {M}.b -\n{M} {M}.c uint8:0\n{TWO} {TWO}.d uint8:0\n'
            f'{three} {three}.e uint8:0\n')
    if rc != 0 or out != want:
        problems.append(f'requests: exit {rc}, output {out!r}, not {want!r}')
    for name, text in (('fields', f'{M} {M}.a\n'), ('twice', f'{M} {M}.a -\n{M} {M}.a uint8:0\n'),
                       ('empty', '# none\n\n')):
        bad = os.path.join(work, f'{name}.txt')
        write(bad, text)
        rc, out = run('requests', bad)
        if rc != 2 or out != '':
            problems.append(f'requests ({name}): exit {rc}, output {out!r}, not 2 and nothing')
    certify = os.path.join(work, 'certify')
    published = os.path.join(certify, 'lean', 'BridgeCertify', 'Batch_2e_Mod.olean')
    write(published, '')
    write(os.path.join(certify, 'log', 'certify-Batch_2e_Mod.log'),
          f'check of {M}.a at the .olean of {M}\nbridge {M}.b: refused: {M}.b is not certified: no total\n'
          f'bridge summary: 1 bridged, 1 refused\nwrote BridgeCertify.Batch_2e_Mod to {published}\n')
    write(os.path.join(certify, 'log', 'certify-Batch_2e_Three.log'),
          f'check of {three}.e at the .olean of {three}\nbridge summary: 1 bridged, 0 refused\n'
          f'certify --bridge: the axiom audit failed\n')
    write(os.path.join(work, 'requests.txt'), want)
    measure = os.path.join(work, 'measure')
    rc, out = run('requested', os.path.join(work, 'requests.txt'), certify, measure)
    got = [line.rstrip('\n').split('\t') for line in open(os.path.join(measure, 'requests.tsv'))] \
        if os.path.exists(os.path.join(measure, 'requests.tsv')) else []
    expect = [(f'{M}.a', 'bridged', ''), (f'{M}.b', 'refused', 'not certified by this run'),
              (f'{M}.c', 'failed', ''), (f'{TWO}.d', 'failed', ''), (f'{three}.e', 'checked', '')]
    if rc != 0 or [(g[1], g[3], g[4]) for g in got] != expect or any(g[2] != 'requested' for g in got) or \
            not got[2][5].startswith('no line for it in ') or not got[3][5].startswith('no certify log ') or \
            'the axiom audit failed' not in got[4][5]:
        problems.append(f'requested: exit {rc}, requests.tsv {got}, output {out!r}')
    write(os.path.join(work, 'stages.txt'), 'build 0 1\ncertify 1 5\n')
    rc, out = run('summary', measure, certify, os.path.join(work, 'stages.txt'), os.path.join(work, 'c5.log'),
                  os.path.join(work, 'release.txt'), os.path.join(work, 'rows.tsv'))
    rows = {line.split('\t')[1]: tuple(line.split('\t')[2:5]) for line in open(os.path.join(work, 'rows.tsv'))} \
        if os.path.exists(os.path.join(work, 'rows.tsv')) else {}
    if rows.get(f'{M}.a') != ('refused', 'export', 'certify') or \
            rows.get(f'{M}.b') != ('refused', 'certify --bridge', 'not certified by this run') or len(rows) != 5 or \
            f'# rows (3 modules: {M} {TWO} {three}): release application compiled at 0 of 5 requested rows' not in out:
        problems.append(f'summary of requested rows: {rows}, {out.splitlines()[-1:]}')
    sh = os.path.join(os.path.dirname(ROWS), 'rows.sh')
    for name, env, args in (('modules beside the file', {'ROWS_REQUESTS': good}, [M]),
                            ('a malformed file', {'ROWS_REQUESTS': os.path.join(work, 'fields.txt')}, []),
                            ('ROWS_ONLY', {'ROWS_REQUESTS': good, 'ROWS_ONLY': good}, [])):
        copy = os.path.join(work, 'copy')
        p = subprocess.run(['sh', sh, copy] + args, capture_output=True, text=True, cwd=work,
                           env=dict(os.environ, **env))
        if p.returncode != 2 or os.path.exists(copy):
            problems.append(f'rows.sh with {name}: exit {p.returncode}, copy made {os.path.exists(copy)}, '
                            f'{(p.stdout + p.stderr)[-300:]!r}')
    text = open(sh).read()
    for want in ('if [ -z "$requests" ]; then\n  stage measure ', '  stage select Python ',
                 'rows.py requested "$w/requests.txt" build/bridge/certify "$w/measure"'):
        if want not in text:
            problems.append(f'rows.sh: no {want!r}')
    return problems


def main(argv):
    # absolute: compose.sh's assumption loop runs in a subdirectory and writes CERTIFY_REFUSED there
    work = os.path.abspath(argv[0] if argv else 'build/bridge/certify/tests/rows')
    problems = []
    measure, certify = fixture(os.path.join(work, 'a'))
    rc, out = run('select', measure)
    want = ''.join(f'{M} {M}.{n} uint8:0\n' for n in ['ok', 'nofront', 'c5fail', 'relfail', 'noentry', 'asm'])
    want += f'{TWO} {TWO}.two uint8:0\n'
    if rc != 0 or out != want:
        problems.append(f'select: exit {rc}, output {out!r}, not {want!r}')
    a = os.path.join(work, 'a')
    rc, out = run('summary', measure, certify, os.path.join(a, 'stages.txt'), os.path.join(a, 'c5.log'),
                  os.path.join(a, 'release.txt'), os.path.join(a, 'rows.tsv'))
    got = {}
    for line in open(os.path.join(a, 'rows.tsv')):
        p = line.rstrip('\n').split('\t')
        got[p[1].rsplit('.', 1)[-1]] = (p[2], p[3], p[4])
    expect = {'ok': ('compiled', 'release', ''),
              'nofront': ('refused', 'front end', 'not reached'),
              'c5fail': ('refused', 'c5 instance', 'failed'),
              'relfail': ('refused', 'release', 'conditional theorem checked'),
              'noentry': ('refused', 'export', 'no entry'),
              'lean': ('refused', 'certify --bridge', 'lean only: an unsigned long result'),
              'refused': ('refused', 'certify --bridge', 'a parameter or result type'),
              'nopoint': ('refused', 'export', 'no entry'),
              'asm': ('refused', 'export', 'assumptions'),
              'two': ('refused', 'export', 'no entry')}
    if got != expect:
        problems.append(f'summary: {got} not {expect}')
    details = {line.split('\t')[1].rsplit('.', 1)[-1]: line.split('\t')[5] for line in open(os.path.join(a, 'rows.tsv'))}
    if details.get('asm') != 'Certify5_asm: 2 of 9 assumptions not in x: 2 k':
        problems.append(f'summary: the detail of the refused instance is {details.get("asm")!r}')
    lines = [line for line in out.splitlines() if line.startswith('# rows ')]
    want_lines = [f'# rows {M}: release application compiled at 1 of 9 in-scope rows; refused: ',
                  f'# rows {TWO}: release application compiled at 0 of 1 in-scope rows; refused: export: no entry 1',
                  f'# rows (2 modules: {M} {TWO}): release application compiled at 1 of 10 in-scope rows; refused: ']
    if len(lines) != 3 or any(not g.startswith(w) for g, w in zip(lines, want_lines)) or \
            'export: assumptions 1' not in lines[0]:
        problems.append(f'summary count lines: {lines}')
    hooks = {}
    for line in open(os.path.join(a, 'rows.tsv')):
        p = line.rstrip('\n').split('\t')
        hooks[p[1].rsplit('.', 1)[-1]] = tuple(p[6:])
    t = 'certify1_okWrap_Batch_Mod_ok'
    want = (f'Release.ReleaseCertify1_okWrap_Batch_Mod_ok.{t}_release',
            'Bridge.EvalExpr.Box Bridge.ImportStep.BridgeCertifyEntry_Certify1_ok_Runs '
            '(bound to BridgeCertifyEntry.Certify1_ok_runs)',
            f'Frontend.CompilesCertify1_okWrap_Batch_Mod_ok.{t}_compiles : '
            'Compiler.transf_clight_program CompareCertify1_okWrap.E = OK tp')
    if hooks.get('ok') != want or hooks.get('lean') != ('-', '-', '-'):
        problems.append(f'hooks: ok {hooks.get("ok")}, lean {hooks.get("lean")}, not {want} and -')
    measure, certify = fixture(os.path.join(work, 'b'), compose_rc=1)
    b = os.path.join(work, 'b')
    rc, out = run('summary', measure, certify, os.path.join(b, 'stages.txt'), os.path.join(b, 'c5.log'),
                  os.path.join(b, 'release.txt'), os.path.join(b, 'rows.tsv'))
    stages = {line.split('\t')[1].rsplit('.', 1)[-1]: tuple(line.rstrip('\n').split('\t')[2:5])
              for line in open(os.path.join(b, 'rows.tsv'))}
    if stages.get('ok') != ('refused', 'export', 'compose') or stages.get('asm') != ('refused', 'export', 'assumptions') \
            or 'compiled at 0 of 10' not in out:
        problems.append(f'summary after a failed compose: {stages.get("ok")}, {stages.get("asm")}, {out.splitlines()[-1:]}')
    problems += c4_split(os.path.join(work, 'c4'))
    problems += refusal(os.path.join(work, 'refusal'))
    problems += generated(os.path.join(work, 'generate'))
    problems += must_list(os.path.join(work, 'must'))
    problems += only_and_auto(os.path.join(work, 'only'))
    problems += requests_mode(os.path.join(work, 'requests'))
    for p in problems:
        print(f'FAIL {p}')
    print(f'check_rows: {"ok" if not problems else "FAILED"}')
    return 1 if problems else 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
