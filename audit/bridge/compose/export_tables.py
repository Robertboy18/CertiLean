#!/usr/bin/env python3
# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Authors: Robert Joseph George
"""ExportTables.v, ExportStage's table theorem at every export of the helper generator.

  export_tables.py gen DIR          write ExportTables.v (stdout) from DIR, the output directory of
                                    audit/compcert/helper_exports.sh (Export<X>.v, Check<X>.v, Ctor<X>.v)
  export_tables.py check DIR FILE   FILE is the file gen writes from DIR (provenance check)
  export_tables.py test             the unit test (a mixed table of exports in a scratch directory)

The exports are the words of helper_exports.sh's `mods=` line, in that order.  Each export X is
classified by the program and the facts the generator wrote for it (one row per export; an export
whose Export<X>.v, Check<X>.v or Ctor<X>.v is missing is refused, with every other row still
classified); its shape is the program's (Export<X>.v defines _lean_box_uint32 or not), and each shape
needs its facts:
  three  Export<X>.v defines _lean_box_uint32: Check<X>.v has the SimplLocals equations of
         lean_box_uint32, lean_box, lean_ctor_set, lean_ctor_obj_cptr, lean_to_ctor and
         lean_alloc_ctor and export_ctor_layout, Ctor<X>.v has alloc_ctor_export and Export<X>.v
         defines prog, _lean_alloc_ctor and _lean_ctor_set: ExportTables.v gets the theorem <x>_table
         (x the lowercase export name), table_bodies Transport.helper_rows at the table
         h3k _lean_box_uint32 _lean_alloc_ctor _lean_ctor_set of the export, proved by ExportStage's
         tactic export_table3 from those facts; WrapOfWrap's theorem is ExportStage's
         wrapof_t3_table (the table wrapof_t3), named in the file's header and not repeated.
  two    Export<X>.v defines no _lean_box_uint32 (the two-helper table): the same facts but
         lean_box_uint32's and lean_box's: <x>_table, table_bodies Transport.helper_rows at the
         table h2k _lean_alloc_ctor _lean_ctor_set, by ExportStage's tactic export_table2.
  other  a shape's facts missing: no theorem; the header names the missing facts.
Each theorem <x>_table is followed by its route, the Corollary <x>_table_route: ExportStage's
table_route at <x>_table and SemK.ext_table_only, the assembly of every compilation of the export
simulates the export with the table's helpers external, under the
helper record and the rows of Transport.helper_rows (FrontendTable.wrapof_linked_route's proof, which
is WrapOfWrap's route and is not repeated).
gen exits 1 when a row is refused (the file is still written) or no export has a theorem.
"""
import os
import re
import textwrap
import shutil
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.normpath(os.path.join(HERE, '..', '..', '..'))
GEN_SH = os.path.join(ROOT, 'audit', 'compcert', 'helper_exports.sh')
STAGE = os.path.join(HERE, 'ExportStage.v')

CHECK = ['export_lean_box_uint32', 'export_lean_box', 'export_lean_ctor_set', 'export_lean_ctor_obj_cptr',
         'export_lean_to_ctor', 'export_lean_alloc_ctor', 'export_ctor_layout']
EXPORT = ['prog', '_lean_box_uint32', '_lean_alloc_ctor', '_lean_ctor_set']
# The facts of each shape, in the order its tactic takes them, and its table and tactic.
SHAPES = {
    'three': (CHECK, EXPORT, 'h3k', 'export_table3', 'export_table_bodies',
              '[lean_box_uint32], [lean_alloc_ctor] and', ''),
    'two': (CHECK[2:], EXPORT[:1] + EXPORT[2:], 'h2k', 'export_table2', 'export_table2_bodies',
            '[lean_alloc_ctor] and', '; no [lean_box_uint32]'),
}
# The exports whose theorem is in ExportStage.v (X -> the theorem's name there).
STAGED = {'WrapOfWrap': 'wrapof_t3_table'}

LICENSE = ('(* Copyright (c) 2026 Robert Joseph George. All rights reserved. Authors: Robert Joseph George. '
           'SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)')


def mods_of(path):
    with open(path) as f:
        for line in f:
            m = re.fullmatch(r'mods="([A-Za-z0-9 ]*)"\s*', line)
            if m:
                return m.group(1).split()
    raise SystemExit('export_tables: no mods="..." line in %s' % path)


def names(path, kinds):
    with open(path) as f:
        text = f.read()
    return set(re.findall(r'^(?:%s)\s+([A-Za-z_][A-Za-z0-9_\']*)' % '|'.join(kinds), text, re.M))


def classify(d, x):
    """(shape, detail): shape is three, two, other or refused."""
    files = {k: os.path.join(d, '%s%s.v' % (k, x)) for k in ('Export', 'Check', 'Ctor')}
    missing = [os.path.basename(p) for p in files.values() if not os.path.isfile(p)]
    if missing:
        return 'refused', 'missing ' + ', '.join(missing)
    defs = names(files['Export'], ['Definition'])
    shape = 'three' if '_lean_box_uint32' in defs else 'two'
    check, export = SHAPES[shape][:2]
    have = names(files['Check'], ['Lemma', 'Theorem'])
    lack = [n for n in check if n not in have]
    if 'alloc_ctor_export' not in names(files['Ctor'], ['Lemma', 'Theorem']):
        lack.append('Ctor%s.alloc_ctor_export' % x)
    lack += ['Export%s.%s' % (x, n) for n in export if n not in defs]
    if not lack:
        return shape, '' if shape == 'three' else 'no lean_box_uint32'
    return 'other', 'missing ' + ', '.join(lack) + ('' if shape == 'three' else ' (no lean_box_uint32)')


def theorem(x, shape):
    e, c, k = 'HelperExports.Export' + x, 'HelperExports.Check' + x, 'HelperExports.Ctor' + x
    check, export, table, tactic, general, helpers, note = SHAPES[shape]
    name = x.lower() + '_table'
    facts = ' '.join('%s.%s' % (c, n) for n in check)
    ids = ' '.join('%s.%s' % (e, n) for n in export[1:])
    doc = ('[table_bodies Transport.helper_rows] at the table of %s [lean_ctor_set] of ccomp\'s export of '
           '%s.c ([Export%s.prog]%s), at every SimplLocals output [Ex2]: ExportStage\'s [%s] there, by [%s] '
           'from Check%s.v\'s equations and layout and Ctor%s.v\'s [alloc_ctor_export].  Premise: the helper '
           'record [LeanRuntimeHelperContracts] (E23).  One program.' % (helpers, x, x, note, general, tactic, x, x))

    def wrap(text, indent):
        return textwrap.wrap(text, width=100, subsequent_indent=indent, break_long_words=False,
                             break_on_hyphens=False)
    return name, '\n'.join(
        wrap('(** ' + doc + ' *)', '    ') +
        ['Theorem %s Ex2 init_run mark_run io_error :' % name,
         '  SimplLocals.transf_program %s.prog = OK Ex2 ->' % e,
         '  LeanRuntimeHelpers.LeanRuntimeHelperContracts init_run mark_run io_error external_functions_sem ->',
         '  table_bodies Frontend.Transport.helper_rows'] +
        wrap('    (SemK.ext_table %s.prog (%s %s)) Ex2.' % (e, table, ids), '      ') +
        ['Proof.'] +
        wrap('  intros T Rh. %s T %s' % (tactic, facts), '    ') +
        ['    (%s.alloc_ctor_export Ex2 T init_run mark_run io_error Rh).' % k, 'Qed.', ''])


def route(x, shape):
    e = 'HelperExports.Export' + x
    export, table = SHAPES[shape][1], SHAPES[shape][2]
    name = x.lower() + '_table_route'
    ids = ' '.join('%s.%s' % (e, n) for n in export[1:])
    doc = ('ROUTE at ccomp\'s export of %s.c ([Export%s.prog]): under the helper record (E23) and the rows of '
           '[Transport.helper_rows], the assembly [tp] of every compilation of the export simulates the export '
           'with the helpers of its table [%s] external: ExportStage\'s [table_route] at [%s] and '
           '[SemK.ext_table_only] (FrontendTable.wrapof_linked_route\'s proof).  One program.'
           % (x, x, table, x.lower() + '_table'))

    def wrap(text, indent):
        return textwrap.wrap(text, width=100, subsequent_indent=indent, break_long_words=False,
                             break_on_hyphens=False)
    return name, '\n'.join(
        wrap('(** ' + doc + ' *)', '    ') +
        ['Corollary %s Ex2 init_run mark_run io_error tp :' % name,
         '  SimplLocals.transf_program %s.prog = OK Ex2 ->' % e,
         '  LeanRuntimeHelpers.LeanRuntimeHelperContracts init_run mark_run io_error external_functions_sem ->',
         '  (forall p q, List.Forall (Frontend.Transport.row_ok p q) Frontend.Transport.helper_rows) ->',
         '  Compiler.transf_clight_program %s.prog = OK tp ->' % e,
         '  Smallstep.forward_simulation'] +
        wrap('    (Clight.semantics1 (Bridge.CallsAdmitted.ext_prog (SemK.ext_table %s.prog (%s %s)) %s.prog))'
             % (e, table, ids, e), '      ') +
        ['    (Asm.semantics tp).',
         'Proof.',
         '  intros S Rh ROWS C.',
         '  exact (table_route _ _ _ Ex2 tp ROWS (SemK.ext_table_only _ _) S',
         '    (%s Ex2 init_run mark_run io_error S Rh) C).' % (x.lower() + '_table'),
         'Qed.', ''])


def gen(d, mods, stage_text):
    rows = [(x,) + classify(d, x) for x in mods]
    bad = [r for r in rows if r[1] == 'refused']
    for x, n in STAGED.items():
        if not re.search(r'^Theorem %s\b' % n, stage_text, re.M):
            raise SystemExit('export_tables: ExportStage.v has no Theorem %s (the instance of %s)' % (n, x))
    gens = [(x, s) for x, s, _ in rows if s in SHAPES and x not in STAGED]
    staged = [x for x, s, _ in rows if s == 'three' and x in STAGED]
    if not gens and not staged:
        raise SystemExit('export_tables: no export with a theorem')
    out = [LICENSE, '',
           '(* Generated by audit/bridge/compose/export_tables.py from the exports of',
           '   audit/compcert/helper_exports.sh: do not edit. *)', '',
           '(** * ExportStage\'s table theorems at every export of the generator', '',
           '  [export_table_bodies] at the table [h3k] of [lean_box_uint32], [lean_alloc_ctor] and',
           '  [lean_ctor_set] of each export of audit/compcert/helper_exports.sh that has the three',
           '  bodies, by ExportStage\'s tactic [export_table3], and [export_table2_bodies] at the table',
           '  [h2k] of [lean_alloc_ctor] and [lean_ctor_set] of each export without [lean_box_uint32],',
           '  by [export_table2], from the facts the generator wrote for it (Check<X>.v\'s SimplLocals',
           '  equations of the bodies and the helpers they call, its [export_ctor_layout], Ctor<X>.v\'s',
           '  [alloc_ctor_export]); one theorem per export, each one program, under the helper record',
           '  E23, and after it its route [<x>_table_route]: ExportStage\'s [table_route] there with',
           '  [SemK.ext_table_only] (WrapOfWrap.c\'s route is',
           '  FrontendTable.wrapof_linked_route).  The exports, in helper_exports.sh\'s order:']
    for x, s, det in rows:
        if s == 'three' and x in STAGED:
            out.append('  - %s.c: ExportStage.%s (the table [ExportStage.wrapof_t3]).' % (x, STAGED[x]))
        elif s == 'three':
            out.append('  - %s.c: [%s] (the table [h3k]).' % (x, x.lower() + '_table'))
        elif s == 'two':
            out.append('  - %s.c: [%s] (the table [h2k]: %s).' % (x, x.lower() + '_table', det))
        else:
            out.append('  - %s.c: not covered (%s).' % (x, det))
    out[-1] += ' *)'
    out += ['', 'From compcert Require Import Errors AST Events Ctypes Clight.',
            'From compcert Require SimplLocals Smallstep Compiler Asm.',
            'Require Import Bridge.ExportStage.', 'Require Bridge.SemK Bridge.LeanRuntimeHelpers Bridge.CallsAdmitted.',
            'From Frontend Require Transport.']
    out += ['Require HelperExports.Export%s HelperExports.Check%s HelperExports.Ctor%s.' % (x, x, x) for x, _ in gens]
    out.append('')
    for x, shape in gens:
        out.append(theorem(x, shape)[1])
        out.append(route(x, shape)[1])
    return '\n'.join(out), bad


def main(argv):
    if len(argv) == 3 and argv[1] == 'gen':
        text, bad = gen(argv[2], mods_of(GEN_SH), open(STAGE).read())
        sys.stdout.write(text)
        for x, _, det in bad:
            print('export_tables: %s refused (%s)' % (x, det), file=sys.stderr)
        return 1 if bad else 0
    if len(argv) == 4 and argv[1] == 'check':
        text, bad = gen(argv[2], mods_of(GEN_SH), open(STAGE).read())
        with open(argv[3]) as f:
            ok = f.read() == text and not bad
        print('export_tables: %s %s' % ('ok' if ok else 'FAILED', argv[3] if ok else
              '%s is not the file gen writes from %s' % (argv[3], argv[2])))
        return 0 if ok else 1
    if len(argv) == 2 and argv[1] == 'test':
        return test()
    print(__doc__, file=sys.stderr)
    return 2


def test():
    """A mixed table: three- and two-helper exports, each shape without a fact it needs, one refused."""
    scratch = os.path.join(ROOT, 'build', 'scratch', 'export_tables_test')
    shutil.rmtree(scratch, ignore_errors=True)
    os.makedirs(scratch)

    def write(name, lines):
        with open(os.path.join(scratch, name), 'w') as f:
            f.write('\n'.join(lines) + '\n')
    full = ['Lemma %s: True.' % n for n in CHECK]
    exp = ['Definition %s : ident := 1%%positive.' % n for n in EXPORT]
    for x, check, export in [('A', full, exp), ('B', full[1:], exp[:1] + exp[2:]),
                             ('C', full[:-1], exp), ('D', full, exp), ('S', full, exp),
                             ('E', full[2:-1], exp[:1] + exp[2:]), ('F', full[1:], exp),
                             ('G', full[2:], exp[:1] + exp[2:])]:
        write('Export%s.v' % x, export)
        write('Check%s.v' % x, check)
        if x != 'D':
            write('Ctor%s.v' % x, ['Theorem alloc_ctor_export: True.'])
    stage = 'Theorem wrapof_t3_table Ex2 : True.\n'
    fails = []

    def expect(cond, what):
        if not cond:
            fails.append(what)
    expect(classify(scratch, 'A') == ('three', ''), 'A three')
    expect(classify(scratch, 'B') == ('two', 'no lean_box_uint32'), 'B two')
    expect(classify(scratch, 'C') == ('other', 'missing export_ctor_layout'), 'C other')
    expect(classify(scratch, 'D') == ('refused', 'missing CtorD.v'), 'D refused')
    expect(classify(scratch, 'E') == ('other', 'missing export_ctor_layout (no lean_box_uint32)'), 'E other')
    expect(classify(scratch, 'F') == ('other', 'missing export_lean_box_uint32'), 'F other')
    expect(classify(scratch, 'G') == ('two', 'no lean_box_uint32'), 'G two (no lean_box needed)')
    STAGED['S'] = 'wrapof_t3_table'
    try:
        text, bad = gen(scratch, ['A', 'B', 'C', 'D', 'S', 'E', 'F'], stage)
        expect([b[0] for b in bad] == ['D'], 'gen refuses D only')
        expect('Theorem a_table Ex2' in text and 'Theorem b_table Ex2' in text, 'gen: A and B')
        expect('Corollary a_table_route Ex2' in text and 'Corollary b_table_route Ex2' in text, 'gen: their routes')
        expect(all('Corollary %s_table_route' % x not in text for x in 'cdsef'), 'gen: A\'s and B\'s routes only')
        expect(all('Theorem %s_table' % x not in text for x in 'cdsef'), 'gen: A and B only')
        flat = ' '.join(text.split())
        expect('(h3k HelperExports.ExportA._lean_box_uint32 HelperExports.ExportA._lean_alloc_ctor '
               'HelperExports.ExportA._lean_ctor_set)' in flat, 'gen: A at h3k')
        expect('(h2k HelperExports.ExportB._lean_alloc_ctor HelperExports.ExportB._lean_ctor_set)' in flat,
               'gen: B at h2k')
        expect('export_table3 T HelperExports.CheckA.export_lean_box_uint32' in flat, 'gen: A by export_table3')
        expect('export_table2 T HelperExports.CheckB.export_lean_ctor_set' in flat, 'gen: B by export_table2')
        expect('(Clight.semantics1 (Bridge.CallsAdmitted.ext_prog (SemK.ext_table HelperExports.ExportB.prog (h2k '
               'HelperExports.ExportB._lean_alloc_ctor HelperExports.ExportB._lean_ctor_set)) HelperExports.ExportB.prog))'
               in flat, 'gen: B\'s route at h2k')
        expect('(b_table Ex2 init_run mark_run io_error S Rh) C).' in flat, 'gen: B\'s route by table_route at b_table')
        expect(flat.index('Theorem a_table Ex2') < flat.index('Corollary a_table_route') <
               flat.index('Theorem b_table Ex2') < flat.index('Corollary b_table_route'), 'gen: each route after its table')
        expect('- S.c: ExportStage.wrapof_t3_table' in text, 'gen names the staged instance')
        expect('- B.c: [b_table] (the table [h2k]: no lean_box_uint32).' in text, 'gen names B')
        expect('- E.c: not covered (missing export_ctor_layout (no lean_box_uint32)).' in text, 'gen names E')
        expect('Require HelperExports.ExportC' not in text and 'Require HelperExports.ExportB' in text,
               'gen requires A and B only')
        expect(text == gen(scratch, ['A', 'B', 'C', 'D', 'S', 'E', 'F'], stage)[0], 'gen deterministic')
        try:
            gen(scratch, ['A'], 'Theorem other : True.\n')
            fails.append('gen without the staged theorem')
        except SystemExit:
            pass
        try:
            gen(scratch, ['C', 'E'], stage)
            fails.append('gen without an export that has a theorem')
        except SystemExit:
            pass
    finally:
        del STAGED['S']
    shutil.rmtree(scratch, ignore_errors=True)
    print('export_tables test: %s (%d failures%s)' % ('ok' if not fails else 'FAILED', len(fails),
                                                      ': ' + ', '.join(fails) if fails else ''))
    return 0 if not fails else 1


if __name__ == '__main__':
    sys.exit(main(sys.argv))
