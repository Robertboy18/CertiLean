"""Regression tests of `scripts/corpus.py`: the phase of a row at a Lean version other than the
toolchain of the package comes from the witness outcome recorded there, and a witness rejected at
one version and confirmed or missing at the toolchain, or confirmed at one version and rejected at
the toolchain, is refused; a witness that no corpus module kept at a version writes (of a row in none,
or a second witness that its module leaves out) is not counted from its outcome there (it is
`untested` there); a row declared rejected at a version (the column `rejected`) counts as `R` there, its
module is left out there, and the list is refused when `certilean_imported` is not rejected there or a
rejection there is not declared, in a module or not; the scratch modules (probe, theorems,
deprecation) lie outside every lib glob of the package, so its build never builds them, and the
script refuses to run while the scratch directory of its older versions exists; a guarded
`computes_witness` counts as an instance only when its error is one of `every`; a row whose
arguments are one enumeration has a second witness at its last constructor, whose outcome `read`
records apart (the kind `last`), which follows the rules of the witness and which a module leaves out
when it is rejected at the toolchain; the front-end module of a corpus module has one
`front_end_computes` per `computes` instance of that module and none of a witness without one, a
corpus module without an instance has none, and `excluded` lists the front-end module of each module
that it lists and every module that imports a listed module, directly or not; the commands of a
row with `heartbeats` run in a section that sets `maxHeartbeats`, and a value that is not a number is
refused. Run from the package
root: python3 scripts/corpus_test.py"""

import os
import re
import contextlib
import io
import shutil
import sys
import tempfile
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import corpus  # noqa: E402

BASE = corpus.toolchain()
LATER = corpus.BUILT[0]
CERTIFY = 'info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound]'
PROBE = 'error: computes_witness: (row := probe) but the call f 1 has the row uint32'
KERNEL = 'error: (kernel) declaration type mismatch'


def row():
    return {'function': 'f', 'module': 'M', 'absent': (), 'rejected': (), 'source': 'declared',
            'short': 'f'}


def outcomes(base, later):
    """The outcomes of `f`: certified and probed at both versions, the witness `base` at the
    toolchain and `later` at the other version (`None`: no outcome)."""
    o = {'certify': CERTIFY, corpus.at('certify', LATER): CERTIFY,
         'probe': PROBE, corpus.at('probe', LATER): PROBE}
    for kind, w in (('witness', base), (corpus.at('witness', LATER), later)):
        if w is not None:
            o[kind] = w
    return {'f': o}


def phases(base, later):
    r = row()
    out = outcomes(base, later)
    return (corpus.phase(r, out, set(), {}, BASE)[0], corpus.phase(r, out, set(), {}, LATER)[0])


def compare(base, later):
    r = row()
    out = outcomes(base, later)
    r['phase'] = corpus.phase(r, out, set(), {}, BASE)[0]
    return corpus.compare([r], out, set(), [('M', [r], [r])])


class LaterVersion(unittest.TestCase):
    def setUp(self):
        corpus.LEAN = BASE

    def test_missing(self):
        self.assertEqual(phases('ok', None), ('accepted', 'pending'))
        self.assertEqual(compare('ok', None), {})

    def test_unconfirmed(self):
        self.assertEqual(phases('ok', 'unconfirmed: its corpus module failed (exit status 1)'),
                         ('accepted', 'pending'))

    def test_killed(self):
        self.assertEqual(phases('ok', 'killed: killed by signal 9 after 300 s'), ('accepted', 'K'))
        self.assertEqual(compare('ok', 'killed: killed by signal 9 after 300 s'), {})

    def test_failed(self):
        self.assertEqual(phases('ok', KERNEL), ('accepted', 'K'))
        self.assertEqual(phases('ok', 'error: computes_witness: no return theorem'), ('accepted', 'W'))
        with self.assertRaises(SystemExit):
            compare('ok', KERNEL)

    def test_success(self):
        self.assertEqual(phases('ok', 'ok'), ('accepted', 'accepted'))
        self.assertEqual(compare('ok', 'ok'), {})

    def test_rejected_later_only(self):
        w = 'error: computes_witness: no return theorem'
        self.assertEqual(phases(None, w), ('pending', 'W'))
        with self.assertRaises(SystemExit):
            compare(None, w)

    def test_rejected_toolchain_only(self):
        w = 'error: computes_witness: no return theorem'
        self.assertEqual(phases(w, 'ok'), ('W', 'accepted'))
        with self.assertRaises(SystemExit):
            compare(w, 'ok')
        self.assertEqual(phases(w, None), ('W', 'pending'))
        self.assertEqual(compare(w, None), {})

    def test_same_rejection(self):
        w = 'error: computes_witness: no return theorem'
        self.assertEqual(phases(w, w), ('W', 'W'))
        self.assertEqual(compare(w, w), {})

    def test_outside_modules(self):
        # a row left out of the modules (`K` at the toolchain) with a stale `ok` or no witness outcome at
        # the later version is `untested` there, not `K`, which no check there gave; a row of a module
        # kept there that writes its witness (accepted at the toolchain) is counted from its outcome; a
        # rejection there stays
        for base, later, modules, phase in ((KERNEL, 'ok', [], 'untested'), (KERNEL, None, [], 'untested'),
                                            ('ok', 'ok', None, 'accepted'), (KERNEL, KERNEL, [], 'K')):
            r = row()
            out = outcomes(base, later)
            r['phases'] = {v: corpus.phase(r, out, set(), {}, v) for v in (BASE, LATER)}
            r['phase'] = r['phases'][BASE][0]
            corpus.settle([r], [('M', [r], [r])] if modules is None else modules)
            self.assertEqual(r['phases'][LATER][0], phase)
            if phase == 'untested':
                self.assertIn(f'at Lean {BASE} it is K: {KERNEL[len("error: "):]}', r['phases'][LATER][1])

    def certify_later(self, msg, rejected):
        """`phase` at the later version and `compare` of `f` declared rejected there (`rejected`),
        whose `certilean_imported` there gives `msg`."""
        r = dict(row(), rejected=rejected)
        out = outcomes('ok', None)
        out['f'][corpus.at('certify', LATER)] = msg
        r['phase'] = corpus.phase(r, out, set(), {}, BASE)[0]
        modules = [('M', [r], [r])]
        names = [m[0] for m in corpus.at_version(modules, LATER)]
        return corpus.phase(r, out, set(), {}, LATER)[0], names, corpus.compare([r], out, set(), modules)

    def test_rejected_column(self):
        no = 'error: certilean_imported: R (record): record_imported: f has no compiled code in M'
        # declared rejected: `R` there, its module left out there, the other outcomes not compared
        self.assertEqual(self.certify_later(no, (LATER,)), ('R', [], {}))
        # a rejection that the list does not declare is refused
        with self.assertRaises(SystemExit):
            self.certify_later(no, ())
        # a version declared rejected whose certification succeeds is refused
        with self.assertRaises(SystemExit):
            self.certify_later(CERTIFY, (LATER,))
        # an undeclared rejection of a row in no module is refused too
        r = row()
        out = outcomes(KERNEL, None)
        out['f'][corpus.at('certify', LATER)] = no
        with self.assertRaises(SystemExit):
            corpus.compare([r], out, set(), [])
        with self.assertRaises(SystemExit):
            corpus.check_rejected([r], out, set(), LATER)


def enum_row():
    return dict(row(), types=['Ordering'], function='Ordering.isLE', short='isLE')


def enum_out(base, later):
    """The outcomes of `Ordering.isLE`: its witness accepted at both versions, its second witness
    `base` at the toolchain and `later` at the other version (`None`: no outcome)."""
    o = outcomes('ok', 'ok')['f']
    for kind, w in (('last', base), (corpus.at('last', LATER), later)):
        if w is not None:
            o[kind] = w
    return {'Ordering.isLE': o}


class Last(unittest.TestCase):
    def setUp(self):
        corpus.LEAN = BASE

    def test_call(self):
        r = enum_row()
        self.assertEqual(corpus.last(r), 'Ordering.isLE Ordering.gt')
        self.assertTrue(corpus.witness(r, second=True).startswith(
            'computes_witness CertiLeanAsm.Corpus.isLE.last\n  (call := Ordering.isLE Ordering.gt)'))
        # two arguments, a `Bool` argument (`true` is its last constructor) or given arguments: none
        for extra in ({'types': ['Ordering', 'Ordering']}, {'types': ['Bool']},
                      {'arguments': 'Ordering.eq'}):
            self.assertIsNone(corpus.last(dict(enum_row(), **extra)))

    def phases(self, base, later):
        r = enum_row()
        out = enum_out(base, later)
        r['phase'], r['message'] = corpus.phase(r, out, set(), {}, BASE)
        r['lasts'] = {v: corpus.last_phase(r, out, v) for v in (BASE, LATER)}
        return r, out

    def test_phase(self):
        r, _ = self.phases('ok', None)
        self.assertEqual((r['phase'], r['lasts'][BASE][0], r['lasts'][LATER][0]),
                         ('accepted', 'accepted', 'pending'))
        self.assertTrue(corpus.second(r))
        # rejected at the toolchain: the row keeps its witness, the module leaves the second one out
        r, _ = self.phases(KERNEL, None)
        self.assertEqual((r['phase'], r['lasts'][BASE][0]), ('accepted', 'K'))
        self.assertFalse(corpus.second(r))
        self.assertIn('at the last constructor K', corpus.reason(r))

    def test_compare(self):
        for base, later, refused in (('ok', None, False), ('ok', 'ok', False), ('ok', KERNEL, True),
                                     (KERNEL, 'ok', True), (None, KERNEL, True)):
            r, out = self.phases(base, later)
            modules = [('M', [r], [r])]
            if refused:
                with self.assertRaises(SystemExit):
                    corpus.compare([r], out, set(), modules)
            else:
                self.assertEqual(corpus.compare([r], out, set(), modules), {})

    def settled(self, base, later):
        """`Ordering.isLE` of `enum_out(base, later)` in a module kept at both versions, after `settle`,
        and the lines of the later version and of the row in the table."""
        r, out = self.phases(base, later)
        r['phases'] = {v: corpus.phase(r, out, set(), {}, v) for v in (BASE, LATER)}
        r['call'], r['witness'] = corpus.call(r), out['Ordering.isLE']['witness']
        modules = [('M', [r], [r])]
        self.assertEqual(corpus.compare([r], out, set(), modules), {})
        corpus.settle([r], modules)
        saved = (corpus.DECLARED, corpus.OUT, corpus.TABLE)
        root = tempfile.mkdtemp()
        try:
            corpus.DECLARED, corpus.OUT, corpus.TABLE = (os.path.join(root, 't' + x)
                                                         for x in ('.tsv', '.out.tsv', '.md'))
            with open(corpus.DECLARED, 'w') as f:
                f.write('# the list\n')
            corpus.write_table([r], out, modules, {})
            with open(corpus.TABLE) as f:
                lines = f.read().split('\n')
        finally:
            corpus.DECLARED, corpus.OUT, corpus.TABLE = saved
            shutil.rmtree(root)
        return r, [next(l for l in lines if l.startswith(x)) for x in (f'| {LATER} |', '| `Ordering.isLE`')]

    def test_omitted_missing(self):
        # rejected at the toolchain, the second witness is left out of the module, which keeps the
        # first: without an outcome at the later version it is `untested` there, not pending
        r, (summary, line) = self.settled(KERNEL, None)
        self.assertEqual((r['phases'][LATER][0], r['lasts'][LATER][0]), ('accepted', 'untested'))
        self.assertIn(f'at Lean {BASE} it is K: {KERNEL[len("error: "):]}', r['lasts'][LATER][1])
        self.assertTrue(line.endswith('| K | untested |'), line)
        self.assertIn('| 0 of 1 |', summary)
        self.assertEqual(corpus.emits(r), ('witness',))

    def test_omitted_stale(self):
        # killed at the toolchain, so left out of the module, with a stale success at the later
        # version: `untested` there, not counted among the rows with both witnesses accepted there
        r, (summary, line) = self.settled('killed: signal 9', 'ok')
        self.assertEqual((r['phases'][LATER][0], r['lasts'][LATER][0]), ('accepted', 'untested'))
        self.assertTrue(line.endswith('| K | untested |'), line)
        self.assertIn('| 0 of 1 |', summary)
        self.assertEqual(corpus.emits(r), ('witness',))


class Read(unittest.TestCase):
    """`read` of a corpus module with both witnesses of a row, in a package of one declared row."""
    def setUp(self):
        self.saved = (corpus.ROOT, corpus.DECLARED, corpus.OUT, corpus.NAMESPACE, corpus.LEAN)
        self.root = tempfile.mkdtemp()
        shutil.copy(os.path.join(corpus.ROOT, 'lean-toolchain'), self.root)
        os.makedirs(os.path.join(self.root, 'scripts'))
        os.makedirs(os.path.join(self.root, 'CertiLean', 'Witness', 'Corpus'))
        with open(os.path.join(self.root, 'scripts', 't.tsv'), 'w') as f:
            f.write('group\tmodule\tfunction\ttypes\tshort\nT\tInit.Data.Ord.Basic\tOrdering.isLE\t'
                    'Ordering\tisLE\n')
        corpus.ROOT = self.root
        corpus.DECLARED = os.path.join(self.root, 'scripts', 't.tsv')
        corpus.OUT = os.path.join(self.root, 'scripts', 't.out.tsv')
        corpus.NAMESPACE, corpus.LEAN = 'CertiLeanAsm.Corpus', BASE
        r = corpus.declared()[0]
        self.src = '\n'.join(['-- a module', '', corpus.witness(r), '', corpus.witness(r, second=True),
                              '']).split('\n')
        with open(os.path.join(self.root, 'CertiLean', 'Witness', 'Corpus', 'T.lean'), 'w') as f:
            f.write('\n'.join(self.src))

    def tearDown(self):
        corpus.ROOT, corpus.DECLARED, corpus.OUT, corpus.NAMESPACE, corpus.LEAN = self.saved
        shutil.rmtree(self.root)

    def read(self, lines):
        log = os.path.join(self.root, 'T.log')
        with open(log, 'w') as f:
            f.write('\n'.join(['== CertiLeanAsm.Witness.Corpus.T'] + lines) + '\n')
        corpus.read([log])
        return corpus.outcomes()['Ordering.isLE']

    def test_both(self):
        o = self.read(['CertiLeanAsm.Witness.Corpus.T wall 1.00 s rss 10 KB'])
        self.assertEqual((o['witness'], o['last']), ('ok', 'ok'))

    def test_last_rejected(self):
        at = next(k for k, l in enumerate(self.src) if l.endswith('.isLE.last')) + 1
        o = self.read([f'CertiLeanAsm/Witness/Corpus/T.lean:{at}:0: error: (kernel) declaration type mismatch',
                       'Command exited with non-zero status 1',
                       'CertiLeanAsm.Witness.Corpus.T wall 1.00 s rss 10 KB'])
        self.assertEqual(o['last'], 'error: (kernel) declaration type mismatch')
        self.assertTrue(o['witness'].startswith('unconfirmed: '))


def covers(glob, module):
    """Whether a lib glob of Lake names the module: `M.+` names M and its submodules, `M.*` its
    submodules, any other glob the module of its name."""
    if glob.endswith(('.+', '.*')):
        return module.startswith(glob[:-1]) or glob.endswith('.+') and module == glob[:-2]
    return module == glob


class Scratch(unittest.TestCase):
    def test_outside_lib(self):
        text = open(os.path.join(corpus.ROOT, 'lakefile.toml')).read()
        globs = [g for l in re.findall(r'^globs = \[(.*)\]$', text, re.M)
                 for g in re.findall(r'"([^"]+)"', l)]
        self.assertTrue(globs)
        self.assertTrue(covers('CertiLean.+', 'CertiLeanAsm.Witness.Corpus.Probe.Bool'))
        for name in ('Bool', 'RandomBool', 'Theorems', 'Deprecated'):
            path, module = corpus.scratch(name)
            # `read` finds the source of a module from its name
            self.assertEqual(path, os.path.join(corpus.ROOT, *module.split('.')) + '.lean')
            self.assertFalse(any(covers(g, module) for g in globs), module)

    def test_old_scratch(self):
        saved = corpus.OLD_SCRATCH
        root = tempfile.mkdtemp()
        try:
            corpus.OLD_SCRATCH = os.path.join(root, 'Probe')
            corpus.old_scratch()
            os.makedirs(corpus.OLD_SCRATCH)
            with self.assertRaises(SystemExit):
                corpus.old_scratch()
        finally:
            corpus.OLD_SCRATCH = saved
            shutil.rmtree(root)


class Existing(unittest.TestCase):
    """`existing` of a module of CertiLeanAsm/Witness with an unguarded `computes_witness`, a guarded one
    whose error is of `every` (it adds `computes`) and a guarded one with an earlier error."""
    def test_guarded(self):
        saved = corpus.ROOT
        root = tempfile.mkdtemp()
        try:
            os.makedirs(os.path.join(root, 'CertiLean', 'Witness'))
            with open(os.path.join(root, 'CertiLean', 'Certify.lean'), 'w') as f:
                f.write('')
            text = ['computes_witness A.a', '  (call := a 1)', '',
                    '/-- error: computes_witness: `every`: a premise -/', '#guard_msgs in',
                    'computes_witness A.b', '  (call := b 2)', '',
                    '/-- error: computes_witness: no return theorem -/', '#guard_msgs in',
                    'computes_witness A.c', '  (call := c 3)', '']
            with open(os.path.join(root, 'CertiLean', 'Witness', 'A.lean'), 'w') as f:
                f.write('\n'.join(text))
            corpus.ROOT = root
            instances = corpus.existing()[1]
        finally:
            corpus.ROOT = saved
            shutil.rmtree(root)
        self.assertEqual(instances, {'a': ('CertiLeanAsm.Witness.A', 'a 1'),
                                     'b': ('CertiLeanAsm.Witness.A', 'b 2')})


class Front(unittest.TestCase):
    """The front-end modules (`front_instances`, `write_front`) and their lines in `excluded`, with
    the modules that import them."""
    def setUp(self):
        self.saved = (corpus.ROOT, corpus.FRONTDIR, corpus.DECLARED, corpus.OUT, corpus.NAMESPACE,
                      corpus.LEAN)
        self.root = tempfile.mkdtemp()
        shutil.copy(os.path.join(corpus.ROOT, 'lean-toolchain'), self.root)
        for d in (('scripts',), ('CertiLean', 'Witness', 'Corpus')):
            os.makedirs(os.path.join(self.root, *d))
        corpus.ROOT = self.root
        corpus.FRONTDIR = os.path.join(self.root, 'CertiLean', 'FrontEnd', 'Witness', 'Corpus')
        corpus.DECLARED = os.path.join(self.root, 'scripts', 't.tsv')
        corpus.OUT = os.path.join(self.root, 'scripts', 't.out.tsv')
        corpus.NAMESPACE, corpus.LEAN = 'CertiLeanAsm.Corpus', BASE

    def tearDown(self):
        (corpus.ROOT, corpus.FRONTDIR, corpus.DECLARED, corpus.OUT, corpus.NAMESPACE,
         corpus.LEAN) = self.saved
        shutil.rmtree(self.root)

    def chunk(self):
        """A row with both witnesses accepted, a guarded witness with an error of `every` (it adds
        `computes`), one with an earlier error and a rejected row."""
        enum = dict(enum_row(), phase='accepted', call='Ordering.isLE Ordering.lt',
                    message='computes_witness: (row := probe) but the call Ordering.isLE Ordering.lt '
                            'has the row uint8', lasts={BASE: ('accepted', '')})
        every = dict(row(), function='g', short='g', phase='W', call='g 1',
                     message='computes_witness: `every`: a premise')
        early = dict(row(), function='h', short='h', phase='W', call='h 2',
                     message='computes_witness: no return theorem')
        rejected = dict(row(), function='k', short='k', phase='R', call='k 3', message='no')
        return [enum, every, early, rejected]

    def test_instances(self):
        self.assertEqual(corpus.front_instances(self.chunk()),
                         [('isLE', 'Ordering.isLE Ordering.lt'), ('isLE.last', 'Ordering.isLE Ordering.gt'),
                          ('g', 'g 1')])

    def test_write(self):
        self.assertTrue(corpus.write_front('T', self.chunk()))
        with open(os.path.join(corpus.FRONTDIR, 'T.lean')) as f:
            text = f.read()
        self.assertIn('\nimport CertiLeanAsm.FrontEnd.Corpus\nimport CertiLeanAsm.Witness.Corpus.T\n', text)
        self.assertEqual(re.findall(r'^front_end_computes (\S+)$', text, re.M),
                         ['CertiLeanAsm.Corpus.isLE', 'CertiLeanAsm.Corpus.isLE.last', 'CertiLeanAsm.Corpus.g'])
        self.assertIn('- `Corpus.isLE.last.computesC`: `Ordering.isLE Ordering.gt`;', text)
        self.assertFalse(corpus.write_front('U', self.chunk()[2:]))
        self.assertFalse(os.path.exists(os.path.join(corpus.FRONTDIR, 'U.lean')))

    def test_excluded(self):
        # one row absent at the later version, both witnesses accepted at the toolchain
        with open(corpus.DECLARED, 'w') as f:
            f.write(f'group\tmodule\tfunction\ttypes\tshort\tabsent\n'
                    f'T\tInit.Data.Ord.Basic\tOrdering.isLE\tOrdering\tisLE\t{LATER}\n')
        corpus.write_outcomes({'Ordering.isLE': {
            'certify': CERTIFY, 'witness': 'ok', 'last': 'ok',
            'probe': 'error: computes_witness: (row := probe) but the call Ordering.isLE Ordering.lt '
                     'has the row uint8'}})
        with open(os.path.join(self.root, 'CertiLean', 'Certify.lean'), 'w') as f:
            f.write('')
        with open(os.path.join(self.root, 'CertiLean', 'Witness', 'Corpus', 'T.lean'), 'w') as f:
            f.write('')
        # the front-end module of a listed module must exist
        with self.assertRaises(SystemExit):
            corpus.excluded(LATER)
        os.makedirs(corpus.FRONTDIR)
        with open(os.path.join(corpus.FRONTDIR, 'T.lean'), 'w') as f:
            f.write('')
        # a module importing the front-end module, one importing that module, and one importing
        # neither (a line `import` in a comment or after the header is not an import)
        files = {('FrontEnd', 'Witness', 'X.lean'):
                 'module\n-- a comment\npublic import CertiLeanAsm.FrontEnd.Witness.Corpus.T\n',
                 ('Y.lean',):
                 '/- a\ncomment -/\nimport CertiLean.Certify\n'
                 'import all CertiLeanAsm.FrontEnd.Witness.X\n',
                 ('Z.lean',):
                 'import CertiLean.Certify\n/-!\nimport CertiLeanAsm.Witness.Corpus.T\n-/\n'
                 'def z := 0\nimport CertiLeanAsm.FrontEnd.Witness.X\n'}
        for parts, text in files.items():
            with open(os.path.join(self.root, 'CertiLean', *parts), 'w') as f:
                f.write(text)
        printed = io.StringIO()
        with contextlib.redirect_stdout(printed):
            corpus.excluded(LATER)
        self.assertEqual(printed.getvalue().split(), ['CertiLeanAsm/Witness/Corpus/T.lean',
                                                      'CertiLeanAsm/FrontEnd/Witness/Corpus/T.lean',
                                                      'CertiLeanAsm/FrontEnd/Witness/X.lean',
                                                      'CertiLean/Y.lean'])



class Heartbeats(unittest.TestCase):
    """The column `heartbeats`: the commands of a row that gives it run in a section that sets
    `maxHeartbeats`, and a value that is not a number is refused."""
    def test_scoped(self):
        lines = ['certilean_imported f', '']
        self.assertEqual(corpus.scoped(dict(row(), heartbeats='400000'), lines),
                         ['section', 'set_option maxHeartbeats 400000', '', 'certilean_imported f', '', 'end', ''])
        self.assertEqual(corpus.scoped(row(), lines), lines)
        self.assertEqual(corpus.scoped(dict(row(), heartbeats=''), lines), lines)

    def test_not_a_number(self):
        saved = corpus.DECLARED
        with tempfile.NamedTemporaryFile('w', suffix='.tsv', delete=False) as f:
            f.write('group\tmodule\tfunction\ttypes\theartbeats\nG\tM\tf\tUInt32\tmany\n')
        corpus.DECLARED = f.name
        try:
            with self.assertRaises(SystemExit) as e:
                corpus.declared()
            self.assertIn('heartbeats', str(e.exception))
        finally:
            corpus.DECLARED = saved
            os.remove(f.name)

if __name__ == '__main__':
    unittest.main()
