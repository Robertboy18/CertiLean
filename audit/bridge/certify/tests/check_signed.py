#!/usr/bin/env python3
# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Authors: Robert Joseph George
"""The expected int of a certify row at a mixed table (ROWS; no Rocq without
--rocq):

    check_signed.py [--rocq]

`certify --bridge` prints the expected int of a row as the signed 32-bit value of the entry's word
(LeanCodegenCertify/Bridge.lean, entryAtPoint), so RandomSeed9 sample101's is -1.  A
consumer that refuses every int with a character outside 0-9, or raises an inconsistency for the
whole table at such a row, lets one negative row stop the release record of every row.  The
one policy is release.py's `expected_int` (a canonical signed decimal in [-2^31,
2^31 - 1]; `rocq_int`: Rocq writes it `Integers.Int.repr (-1)`), which the shell consumers read
through audit/bridge/certify/expected.py, and a malformed row is refused alone.  This checks:

- the policy (release.py's functions and expected.py's command line): the signed decimals it
  accepts (0, 42, -1, the two ends of the range) with their Rocq form and unsigned word, and the
  texts it refuses (out of the range, the unsigned form 4294967295 of -1, -0, leading zeros, a +,
  a non-numeral, a non-ASCII digit that str.isdigit accepts; a numeral of 11
  digits and one of 5000 digits, plain and negative, refused by their length before any conversion:
  Python's int() raises a ValueError at more than 4300 digits, which would abort every row), and a
  conversion that fails (int() replaced in release.py by one that raises) is a refusal, not an
  exception;
- the policy is the Lean printer's: Bridge.lean prints a word w >= 2^31 as -(2^32 - w), and at the
  words 0, 1, 42, 2^31 - 1, 2^31, 2^32 - 2 and 2^32 - 1 that print is accepted and its unsigned
  word is w;
- release.py at a mixed table (the scratch tree of tests/check_release.py, its fixtures
  imported unchanged, at the expected ints -1, 0 and 42 with Entry files stating them in Rocq's
  form, and five malformed rows between them: an int 1x, a row of four fields, the unsigned form
  4294967295, a constant that is no Lean name and an int of 5000 digits 9): exit 1, not 2; the three well-formed rows have
  their conditional theorem checked, each malformed row is refused alone with its reason (its
  table line), the summary names them, --generate writes the three release applications (the -1
  row's at `Integers.Int.repr (-1)`), and --apply checks them; an Entry file whose word lemma
  states the unsigned form of -1 (or -1 without parentheses) stays an inconsistency of the inputs
  (exit 2), and so does the release application at the wrong form;
- rows.py reads the release line of a well-formed and of a refused row;
- c5.sh: its check of the row's int (the expected.py line) passes at the signed ints and fails
  at the malformed ones with expected.py's reason, and the Entry file it generates for the row
  (its lines from the row's tag to the end of the Entry heredoc, as in tests/check_c5chain.py)
  states `<t>_word : FrontendEntry.entry_word entry = Integers.Int.repr <the Rocq form>` and the
  row's goal at the same form, with the plain word proof at a nonnegative int and, at a negative
  int -k, first `rewrite (Integers.Int.eqm_samerepr (-k) <2^32 - k>) by (...)`; as
  sample101's word 4294967295 overflows the stack at a full `lazy`, the proof's
  `lazy` keeps `Lean.double` folded and `bin_lits` (defined above it in the file) gives the binary
  value of the numeral, as the chain proof does;
- tests/c5-wrong-row.sh's check and its wrong int (one more, one less at 2^31 - 1): a signed int
  that expected.py accepts and differs from the row's;
- c5.sh --table (run in a scratch root with no row reached, so no Rocq, and CCOMP `false`, which
  no reached row would survive) refuses a
  row with fewer than five fields alone, as release.py does: at a test table with a malformed row
  between two well-formed ones it prints the malformed row's refusal and a line for each other row,
  and its summary is the full one (3 rows, the malformed row among the failed), exit 1; a table of
  malformed rows only does the same; a duplicate identity still fails the table before any row runs
  ("not run"); and a pre-pass (a malformed row fails the table before any row runs), put
  back in c5.sh's text, fails this check.

With --rocq (a Rocq job; needs rocq and COMPCERT_TREE): the first step of c5.sh's
<t>_word at -1 and at -2^31, followed by the rest of its proof, proves `Integers.Int.repr (Z.of_N
<the unsigned word>%N) = Integers.Int.repr (-k)` (Print Assumptions: closed), and the plain
word proof without that step, and that step at a wrong unsigned word, fail.  Exit 1 with the first
failure.
"""
import os
import re
import shutil
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..'))
CERTIFY = os.path.join(ROOT, 'audit', 'bridge', 'certify')
sys.path.insert(0, CERTIFY)
sys.path.insert(0, HERE)
import release  # noqa: E402
import rows  # noqa: E402
import check_release as cr  # noqa: E402  (CERT's fixtures of the release record, unchanged)

C5 = os.path.join(ROOT, 'audit', 'bridge', 'frontend', 'c5.sh')
WRONG = os.path.join(ROOT, 'audit', 'bridge', 'frontend', 'tests', 'c5-wrong-row.sh')
BRIDGE_LEAN = os.path.join(ROOT, 'LeanCodegenCertify', 'Bridge.lean')
HUGE = '9' * 5000   # More digits than Python's int() converts (4300, sys.get_int_max_str_digits)
LEAN_PRINT = 'let int := if word ≥ 2 ^ 31 then s!"-{2 ^ 32 - word}" else s!"{word}"'
REWRITE = ('rewrite (Integers.Int.eqm_samerepr %s %d) by '
           '(hnf; exists (-1)%%Z; vm_compute; reflexivity)')
WORD_PROOF = ['unfold FrontendEntry.entry_word',
              'lazy -[Bridge.Expr.uint32_of_lean Bridge.ImportStep.UInt32_ofNat Integers.Int.repr Lean.double]',
              'rewrite Bridge.Memory.uint32_ofNat_match', 'bin_lits', 'apply (f_equal Integers.Int.repr)', 'vm_compute',
              'reflexivity']
bad = []


def need(what, ok, why):
    if not ok:
        bad.append('%s: %s' % (what, why))
    return ok


def check_expected():
    for text, value, rq, u in [('0', 0, '0', 0), ('42', 42, '42', 42), ('-1', -1, '(-1)', 4294967295),
                               ('2147483647', 2147483647, '2147483647', 2147483647),
                               ('-2147483648', -2147483648, '(-2147483648)', 2147483648)]:
        v, why = release.expected_int(text)
        if need('expected %s' % text, why is None and v == value, 'parse gives %r, %r' % (v, why)):
            need('expected %s' % text, release.rocq_int(v) == rq and release.unsigned_word(v) == u,
                 'rocq %s, unsigned %s' % (release.rocq_int(v), release.unsigned_word(v)))
        r = subprocess.run([sys.executable, os.path.join(CERTIFY, 'expected.py'), text], capture_output=True, text=True)
        need('expected.py %s' % text, r.returncode == 0 and r.stdout == '%s %d\n' % (rq, u),
             'exit %d, output %r' % (r.returncode, r.stdout))
    for text, why in [('2147483648', 'signed 32-bit range'), ('4294967295', 'signed 32-bit range'),
                      ('-2147483649', 'signed 32-bit range'), ('10000000000', '(11 digits, more than 10; refused before'),
                      (HUGE, '(5000 digits, more than 10; refused before the conversion)'),
                      ('-' + HUGE, '(5000 digits, more than 10; refused before the conversion)'), ('-0', 'not a signed decimal'),
                      ('007', 'not a signed decimal'), ('+1', 'not a signed decimal'), ('1x', 'not a signed decimal'),
                      ('', 'not a signed decimal'), ('-', 'not a signed decimal'), ('1.0', 'not a signed decimal'),
                      ('\u0661', 'not a signed decimal')]:
        v, got = release.expected_int(text)
        need('expected %r' % text, v is None and got and why in got, 'parse gives %r, %r' % (v, got))
        r = subprocess.run([sys.executable, os.path.join(CERTIFY, 'expected.py'), text], capture_output=True, text=True)
        need('expected.py %r' % text, r.returncode == 1 and why in r.stdout, 'exit %d, output %r' % (r.returncode, r.stdout))
    # A conversion that fails is the row's refusal, not an exception (int() replaced in release.py)
    def failing(text):
        raise ValueError('a conversion that fails')
    release.int = failing
    try:
        v, got = release.expected_int('42')
    except ValueError as e:
        v, got = None, 'raised %s' % e
    finally:
        del release.int
    need('expected 42, int() failing', v is None and got and got.startswith('the expected int 42 does not convert to an int ('),
         'parse gives %r, %r' % (v, got))
    print('check_signed: expected_int and expected.py: 5 signed ints accepted with their Rocq form and word, 14 texts refused '
          '(3 by their length before the conversion); a failing conversion refused')


def check_lean():
    text = open(BRIDGE_LEAN, encoding='utf-8').read()
    if not need('lean', text.count(LEAN_PRINT) == 1, '%s has %d lines `%s`, not one'
                % (BRIDGE_LEAN, text.count(LEAN_PRINT), LEAN_PRINT)):
        return
    for w in [0, 1, 42, 2 ** 31 - 1, 2 ** 31, 2 ** 32 - 2, 2 ** 32 - 1]:
        printed = '-%d' % (2 ** 32 - w) if w >= 2 ** 31 else '%d' % w
        v, why = release.expected_int(printed)
        need('lean %d' % w, why is None and release.unsigned_word(v) == w,
             'Lean prints %s, expected.py gives %r, %r' % (printed, v, why))
    print('check_signed: Bridge.lean prints the signed value; expected.py accepts it at 7 words, back to the word')


MALFORMED = [('M.D M.D.k BridgeCertifyEntry.Certify4_k lp_k() 1x', 'the expected int 1x is not a signed decimal numeral'),
             ('M.F M.F.n BridgeCertifyEntry.Certify5_n 7', 'fewer than five fields'),
             ('M.G M.G.p BridgeCertifyEntry.Certify6_p lp_p() 4294967295',
              'the expected int 4294967295 is not in the signed 32-bit range'),
             ('M.H M.H.q Bad-Name lp_q() 5', 'Bad-Name is not a Lean constant name'),
             ('M.J M.J.r BridgeCertifyEntry.Certify7_r lp_r() ' + HUGE,
              'the expected int 999999999999...9999[len=5000] is not in the signed 32-bit range')]
WORDS = ['-1', '0', '42']


def mixed_tree(root):
    """CERT's scratch tree at the expected ints WORDS, the table with the malformed rows between."""
    t0 = cr.tree(root)
    table = [' '.join(r) for r in cr.ROWS]
    lines = [table[0], MALFORMED[0][0], table[1], MALFORMED[1][0], table[2], MALFORMED[2][0], MALFORMED[3][0],
             MALFORMED[4][0]]
    cr.write(os.path.join(root, 'entries.txt'), ''.join(l + '\n' for l in lines), t0 - 10)
    return t0


def check_release(work):
    orig_rows, orig_entry = cr.ROWS, cr.entry_v
    cr.ROWS = [r[:4] + (w,) for r, w in zip(orig_rows, WORDS)]
    cr.entry_v = lambda x, tag, entry, word: orig_entry(x, tag, entry, release.rocq_int(int(word)))
    try:
        root = os.path.join(work, 'mixed')
        mixed_tree(root)
        rc, out = cr.run(root)
        table = os.path.join(root, 'entries.txt')
        need('mixed', rc == 1, 'release.py exits %d, not 1:\n%s' % (rc, out))
        for i, (s, m, f, w) in [(1, ('Certify1_f', 'M.A', 'M.A.f', '-1')), (3, ('Certify2_g', 'M.B', "M.B.g'", '0')),
                                (5, ('Certify3_h', 'M.B', 'M.B.h', '42'))]:
            want = 'release row %d %s (%s %s, %s): conditional theorem checked; ' % (i, s, m, f, w)
            need('mixed row %d' % i, any(l.startswith(want) for l in out.splitlines()), 'no line `%s`:\n%s' % (want, out))
        for i, (line, why) in zip([2, 4, 6, 7, 8], MALFORMED):
            fs = line.split()
            want = ('release row %d - (%s %s, %s): refused: malformed row (%s:%d: %s'
                    % (i, fs[0], fs[1], release.shown(fs[-1]) if len(fs) >= 5 else '-', table, i, why))
            got = [l for l in out.splitlines() if l.startswith('release row %d ' % i)]
            need('mixed row %d' % i, len(got) == 1 and got[0].startswith(want) and
                 got[0].endswith('; application: not generated (a malformed row); assembly theorem: not reached'),
                 'not `%s...`: %s' % (want, got))
        summary = [l for l in out.splitlines() if l.startswith('# release (')]
        need('mixed summary', len(summary) == 1 and re.search(
            r'conditional theorem <tag>_entry_compiled checked: 3 of 8: #1 #3 #5 .*without them: none; not reached: none; '
            r'refused \(malformed rows, each alone\): #2 #4 #6 #7 #8$', summary[0]), 'summary %s' % summary)
        # rows.py reads both kinds of line
        found = rows.release_rows(os.path.join(root, 'release.txt'))
        need('rows.py', found.get(('M.A', 'M.A.f'), ('',))[0] == 'conditional theorem checked',
             'the -1 row: %r' % (found.get(('M.A', 'M.A.f')),))
        need('rows.py', found.get(('M.D', 'M.D.k'), ('',))[0].startswith('refused: malformed row ('),
             'the 1x row: %r' % (found.get(('M.D', 'M.D.k')),))
        need('rows.py', found.get(('M.J', 'M.J.r'), ('',))[0].startswith('refused: malformed row ('),
             'the 5000-digit row: %r' % (found.get(('M.J', 'M.J.r')),))
        before = len(bad)
        rc, out = cr.generate(root)
        need('generate', rc == 0 and re.search(r'^# release generate \(.*\): 3 of 8 rows generated: #1 #3 #5; not generated '
                                               r'\(the five Rocq checks not kernel-checked\): none; refused \(malformed '
                                               r'rows\): #2 #4 #6 #7 #8$', out, re.M), 'exit %d:\n%s' % (rc, out))
        for (_, f, const, _, w) in cr.ROWS:
            x, rowid, tag = cr.ids(f, const)
            v = os.path.join(root, 'release', 'Release%s.v' % rowid)
            text = open(v).read() if os.path.exists(v) else ''
            want = 'Terminates Events.E0 (Integers.Int.repr %s)' % release.rocq_int(int(w))
            need('generate %s' % w, text.count(want) == 2, '%s does not state `%s` twice' % (v, want))
        if len(bad) > before:
            return  # no release application to compile and apply
        cr.compile_release(root)
        rc, out = cr.apply(root)
        need('apply', rc == 1 and re.search(r'release application <tag>_release checked: 3 of 8: #1 #3 #5 .*'
                                            r'release application fails: none;', out) and
             re.search(r'refused \(malformed rows, each alone\): #2 #4 #6 #7 #8$', out, re.M), 'exit %d:\n%s' % (rc, out))
        # a forged input stays an inconsistency of the inputs (exit 2): the word lemma at another form
        x, rowid, tag = cr.ids(cr.ROWS[0][1], cr.ROWS[0][2])
        entry = os.path.join(root, 'c4', 'Entry%s.v' % rowid)
        for form in ['4294967295', '-1']:
            cr.sub(entry, 'Integers.Int.repr (-1).', 'Integers.Int.repr %s.' % form)
            rc, out = cr.run(root)
            need('forged %s' % form, rc == 2 and re.search(r'^# release: INCONSISTENT: .*%s_word states `FrontendEntry\.entry_word '
                                                           r'entry = Integers\.Int\.repr %s`, not `FrontendEntry\.entry_word entry = '
                                                           r'Integers\.Int\.repr \(-1\)`' % (tag, re.escape(form)), out, re.M),
                 'exit %d:\n%s' % (rc, out))
            cr.sub(entry, 'Integers.Int.repr %s.' % form, 'Integers.Int.repr (-1).')
        rel = os.path.join(root, 'release', 'Release%s.v' % rowid)
        cr.sub(rel, 'Integers.Int.repr (-1)', 'Integers.Int.repr 4294967295')
        rc, out = cr.apply(root)
        need('forged release', rc == 3 and 'is not the text that release.py generates for the row' in out,
             'exit %d:\n%s' % (rc, out))
    finally:
        cr.ROWS, cr.entry_v = orig_rows, orig_entry
    print('check_signed: release.py: a mixed table (-1, 0, 42 and 5 malformed rows, a 5000-digit int among them): exit 1, '
          'the 3 rows checked, generated and applied, each malformed row refused alone; a forged word form: exit 2 (Entry), '
          '3 (Release)')


def generator(c5):
    """c5.sh's lines from `tag=${lower}_$fid` to the end of the Entry heredoc (check_c5chain.py's)."""
    lines = c5.split('\n')
    start = [i for i, l in enumerate(lines) if l.startswith('tag=${lower}_$fid')]
    heads = [i for i, l in enumerate(lines) if start and i > start[0] and l.startswith('cat > "$work/Entry$rowid.v" <<EOV')]
    ends = [i for i, l in enumerate(lines) if heads and i > heads[0] and l == 'EOV']
    if len(start) != 1 or not ends:
        raise SystemExit('check_signed: FAIL: c5.sh has no single row tag line followed by the Entry heredoc')
    return '\n'.join(lines[start[0]:ends[0] + 1]) + '\n'


def code(text):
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


def c5_text(c5, word):
    """(exit, output, the Entry file, the goal) of c5.sh's generator for sample101's row at `word`."""
    x, f = 'CompareCertify6_sample101Wrap', 'LeanCodegenTest.Corpus.RandomSeed9.sample101'
    fid = re.sub(r'[^A-Za-z0-9_]', '_', f)
    rowid = x + '_' + fid
    with tempfile.TemporaryDirectory() as work:
        env = {'PATH': os.environ.get('PATH', '/usr/bin:/bin'), 'x': x, 'f': f, 'fid': fid, 'rowid': rowid,
               'lower': x[0].lower() + x[1:], 'const': 'BridgeCertifyEntry.CompareCertify6_sample101',
               'entry': 'BridgeCertifyEntry_CompareCertify6_sample101', 'word': word, 'work': work,
               'table': 'audit/bridge/certify/entries.txt', 'p': 'c5 ' + x + ' ' + f}
        script = ('set -eu\nfail=0\ncompile_row() { return 0; }\npython3() { return 2; }\n' + generator(c5)
                  + 'printf "%s\\n" "$goal" > "$work/goal.txt"\n')
        r = subprocess.run(['sh', '-c', script], env=env, cwd=work, capture_output=True, text=True)
        path = os.path.join(work, 'Entry%s.v' % rowid)
        entry = open(path).read() if os.path.isfile(path) else None
        goal = open(os.path.join(work, 'goal.txt')).read() if os.path.isfile(os.path.join(work, 'goal.txt')) else None
        return r.returncode, r.stdout + r.stderr, entry, goal, x[0].lower() + x[1:] + '_' + fid


def word_proof(text, tag):
    flat = ' '.join(code(text).split())
    m = re.search(r'Lemma %s_word : (.*?)\. Proof\.(.*?) Qed\.' % re.escape(tag), flat)
    if not m:
        return None, None
    steps = [' '.join(s.split()) for s in re.split(r'\.(?=\s|$)', m.group(2)) if s.strip()]
    return m.group(1), steps


def check_c5():
    c5 = open(C5).read()
    checks = [l for l in c5.split('\n') if 'audit/bridge/certify/expected.py "$word"' in l]
    if need('c5.sh', len(checks) == 1, '%d lines run expected.py at "$word", not one' % len(checks)):
        need('c5.sh', not re.search(r'case \$word in .*\[!0-9\]', c5), 'c5.sh still refuses a character outside 0-9')
        for word in ['-1', '0', '42', '-2147483648', '2147483647'] + [w for w, _ in [('1x', 0), ('4294967295', 0), ('-0', 0),
                                                                                    (HUGE, 0)]]:
            r = subprocess.run(['sh', '-c', 'set -eu\np=c5\nword=$1\n' + checks[0] + '\necho PASSED\n', 'c5', word],
                               cwd=ROOT, capture_output=True, text=True)
            v, why = release.expected_int(word)
            if why is None:
                need('c5.sh %s' % word, r.returncode == 0 and r.stdout == 'PASSED\n', 'exit %d: %r' % (r.returncode, r.stdout))
            else:
                need('c5.sh %s' % word, r.returncode == 1 and r.stdout == 'c5: FAIL: %s\n' % why,
                     'exit %d: %r' % (r.returncode, r.stdout))
    for word in ['-1', '-2147483648', '0', '42', '2147483647']:
        v, _ = release.expected_int(word)
        rc, out, entry, goal, tag = c5_text(c5, word)
        if not need('c5 %s' % word, rc == 0 and entry and goal, 'the generator exits %d, no Entry file or goal: %s'
                    % (rc, out[-400:])):
            continue
        stmt, steps = word_proof(entry, tag)
        want = 'FrontendEntry.entry_word entry = Integers.Int.repr %s' % release.rocq_int(v)
        need('c5 %s' % word, stmt == want, '%s_word states `%s`, not `%s`' % (tag, stmt, want))
        steps_want = ([REWRITE % (release.rocq_int(v), release.unsigned_word(v))] if v < 0 else []) + WORD_PROOF
        need('c5 %s' % word, steps == steps_want, 'the proof of %s_word is %s, not %s' % (tag, steps, steps_want))
        ltac, lemma = code(entry).find('Ltac bin_lits :='), code(entry).find('Lemma %s_word :' % tag)
        need('c5 %s' % word, 0 <= ltac < lemma, 'the Entry file does not define `Ltac bin_lits` before %s_word' % tag)
        g = 'Terminates Events.E0 (Integers.Int.repr %s)' % release.rocq_int(v)
        need('c5 %s' % word, goal.count(g) == 2, 'the goal does not state `%s` twice: %s' % (g, goal))
        need('c5 %s' % word, (v < 0) == ('eqm_samerepr' in code(entry)), 'eqm_samerepr %s the code of the Entry file at %s'
             % ('not in' if v < 0 else 'in', word))
    print("check_c5: c5.sh's int check at 5 signed ints and 4 malformed ones (a 5000-digit int among them); <t>_word and the goal at -1, -2^31, 0, 42 "
          "and 2^31 - 1 (the eqm_samerepr step at the negative ones only)".replace('check_c5', 'check_signed'))


def check_wrong_row():
    text = open(WRONG).read()
    lines = [l for l in text.split('\n') if 'expected.py "$word"' in l or l.startswith('if [ "$word" = 2147483647 ]')]
    if not need('c5-wrong-row.sh', len(lines) == 2, 'not the two lines of the int (expected.py, the wrong int): %s' % lines):
        return
    for word, wrong in [('-1', '0'), ('0', '1'), ('41', '42'), ('2147483647', '2147483646'), ('-2147483648', '-2147483647'),
                        ('1x', None), ('4294967295', None), (HUGE, None)]:
        r = subprocess.run(['sh', '-c', 'set -u\nm=M; f=F\nword=$1\n' + '\n'.join(lines) + '\necho "WRONG $wrong"\n', 'w', word],
                           cwd=ROOT, capture_output=True, text=True)
        if wrong is None:
            need('c5-wrong-row %s' % word, r.returncode == 1 and r.stdout.startswith('c5-wrong-row: FAIL: (M, F): the expected int '),
                 'exit %d: %r' % (r.returncode, r.stdout))
        else:
            need('c5-wrong-row %s' % word, r.returncode == 0 and r.stdout == 'WRONG %s\n' % wrong and
                 release.expected_int(wrong)[1] is None, 'exit %d: %r' % (r.returncode, r.stdout))
    print('check_signed: c5-wrong-row.sh: the wrong int at 5 signed ints (2^31 - 1 lowered), 3 malformed ints refused '
          '(a 5000-digit int among them)')


def scratch_root(d, c5):
    """A root at d whose audit/ is the tree's but for c5.sh, which is the text c5 (c5.sh cds to its
    own root and writes build/ there)."""
    for rel in ['audit', os.path.join('audit', 'bridge'), os.path.join('audit', 'bridge', 'frontend')]:
        os.mkdir(os.path.join(d, rel))
        for e in os.listdir(os.path.join(ROOT, rel)):
            nxt = os.path.join(rel, e)
            if nxt in (os.path.join('audit', 'bridge'), os.path.join('audit', 'bridge', 'frontend'),
                       os.path.join('audit', 'bridge', 'frontend', 'c5.sh')):
                continue
            os.symlink(os.path.join(ROOT, nxt), os.path.join(d, nxt))
    with open(os.path.join(d, 'audit', 'bridge', 'frontend', 'c5.sh'), 'w') as h:
        h.write(c5)


def c5_table(c5, table):
    """c5.sh (the text c5) --table at a test table of the given lines; its exit code and output."""
    with tempfile.TemporaryDirectory() as d:
        scratch_root(d, c5)
        t, must = os.path.join(d, 't.txt'), os.path.join(d, 'must.txt')
        with open(t, 'w') as h:
            h.write('# a test table\n' + ''.join(line + '\n' for line in table))
        open(must, 'w').close()
        r = subprocess.run(['sh', os.path.join(d, 'audit', 'bridge', 'frontend', 'c5.sh'), '--table', t], cwd=d,
                           env=dict(os.environ, C5_MUST_LIST=must, CCOMP='false'), capture_output=True, text=True, timeout=300)
    return r.returncode, r.stdout + r.stderr


A, B, BAD = 'EmptyByte EmptyByte.f BridgeX.e f() 0', 'Two Two.g BridgeY.e g() 1', 'BadRow only three'


def table_errors(c5):
    """What c5.sh --table (the text c5) gets wrong at the malformed-row tables (no text: right)."""
    errs = []
    rc, out = c5_table(c5, [A, BAD, B])
    summ = [l for l in out.split('\n') if l.startswith('# c5 table (')]
    if rc != 1:
        errs.append('a malformed row between two others: exit %d, not 1' % rc)
    if 'c5 table: row 2: refused: malformed row (fewer than five fields: %s); the other rows go on' % BAD not in out:
        errs.append('a malformed row between two others: no refusal line for row 2')
    for row in (A, B):
        m, f = row.split()[:2]
        if not re.search(r'^c5 table: %s %s: must-pass: not reached: ' % (re.escape(m), re.escape(f)), out, re.M):
            errs.append('a malformed row between two others: no line for the row (%s, %s)' % (m, f))
    if len(summ) != 1 or 'not run' in summ[0] or ': 3 rows, ' not in summ[0] or \
            not re.search(r'failed \(must-pass or not\):[^;]* row2(;| |$)', summ[0]):
        errs.append('a malformed row between two others: the summary is %s, not the full one with row2 failed' % summ)
    rc, out = c5_table(c5, [BAD, 'Bad2 two'])
    summ = [l for l in out.split('\n') if l.startswith('# c5 table (')]
    if rc != 1 or 'c5 table: row 1: refused: malformed row' not in out or 'c5 table: row 2: refused: malformed row' not in out \
            or len(summ) != 1 or 'not run' in summ[0]:
        errs.append('malformed rows only: exit %d, summary %s' % (rc, summ))
    rc, out = c5_table(c5, [A, A.replace('BridgeX.e', 'BridgeZ.e')])
    summ = [l for l in out.split('\n') if l.startswith('# c5 table (')]
    if rc != 1 or len(summ) != 1 or 'not run' not in summ[0] or 'has the identity' not in out:
        errs.append('a duplicate identity: exit %d, summary %s, not "not run"' % (rc, summ))
    return errs


def check_c5_table():
    c5 = open(C5).read()
    errs = table_errors(c5)
    need('c5.sh --table', not errs, '; '.join(errs))
    old = ('    if [ "$#" -lt 6 ]; then echo "c5 table: FAIL: row $rows has fewer than five fields: ${line#* }"; '
           'failures="$failures row$rows"; tfail=1; continue; fi\n')
    new = '    if [ "$#" -lt 6 ]; then malformed="$malformed $rows"; continue; fi\n'
    if need('c5.sh --table', c5.count(new) == 1, 'the pre-pass line %r is not once in c5.sh' % new):
        need('c5.sh --table, negative', table_errors(c5.replace(new, old)),
             'the fail-fast pre-pass (a malformed row fails the table before any row runs) passes the check')
    print('check_signed: c5.sh --table: a malformed row refused alone (between two rows, and malformed rows only), '
          'a duplicate identity not run; the fail-fast pre-pass fails the check')


def check_rocq(c5):
    d = os.environ.get('SIGNED_DIR') or tempfile.mkdtemp(prefix='check_signed.')
    os.makedirs(d, exist_ok=True)
    f = ['(* Generated by audit/bridge/certify/tests/check_signed.py --rocq: c5.sh\'s <t>_word steps. *)',
         '(* the Entry file\'s imports that the steps use *)',
         'From compcert Require Import Coqlib.', 'From compcert Require Integers.',
         'From Stdlib Require Import NArith.', '']
    for word in ['-1', '-2147483648']:
        v, _ = release.expected_int(word)
        rc, out, entry, goal, tag = c5_text(c5, word)
        stmt, steps = word_proof(entry or '', tag)
        u = release.unsigned_word(v)
        name = 'w%d' % -v
        f.append('Lemma %s : Integers.Int.repr (Z.of_N %d%%N) = Integers.Int.repr %s.' % (name, u, release.rocq_int(v)))
        f.append('Proof.\n  %s.\n  apply (f_equal Integers.Int.repr). vm_compute. reflexivity.\nQed.' % steps[0])
        f.append('Print Assumptions %s.' % name)
        f.append('Goal Integers.Int.repr (Z.of_N %d%%N) = Integers.Int.repr %s.' % (u, release.rocq_int(v)))
        f.append('Proof.\n  Fail (apply (f_equal Integers.Int.repr); vm_compute; reflexivity).\n'
                 '  Fail %s.\nAbort.\n' % steps[0].replace(' %d)' % u, ' %d)' % (u - 1)))
    open(os.path.join(d, 'Signed.v'), 'w').write('\n'.join(f) + '\n')
    tree = os.environ['COMPCERT_TREE']
    inc = []
    for sub in 'lib common x86_64 x86 backend cfrontend driver cparser export'.split():
        inc += ['-R', '%s/%s' % (tree, sub), 'compcert.' + sub]
    inc += ['-R', tree + '/flocq', 'Flocq', '-R', tree + '/MenhirLib', 'MenhirLib']
    r = subprocess.run(['rocq', 'compile', '-w', '-all'] + inc + ['Signed.v'], cwd=d, capture_output=True, text=True)
    out = r.stdout + r.stderr
    open(os.path.join(d, 'Signed.out'), 'w').write(out)
    need('rocq', r.returncode == 0, 'Signed.v does not compile (see %s/Signed.out): %s' % (d, out[-600:]))
    closed = out.count('Closed under the global context')
    need('rocq', closed == 2, '%d of the 2 Print Assumptions are closed (%s/Signed.out)' % (closed, d))
    print('check_signed: rocq: %s/Signed.v exit %d, %d Print Assumptions closed, the old proof and a wrong word fail%s'
          % (d, r.returncode, closed, ' (Fail messages printed)' if 'has indeed failed' in out else ''))


def main():
    check_expected()
    check_lean()
    with tempfile.TemporaryDirectory() as work:
        check_release(work)
    check_c5()
    check_wrong_row()
    check_c5_table()
    if '--rocq' in sys.argv[1:]:
        check_rocq(open(C5).read())
    if bad:
        print('\n'.join('check_signed: FAIL: ' + b for b in bad))
        return 1
    print('check_signed: ok (the signed-result policy, the Lean printer, release.py at a mixed table, rows.py, c5.sh, c5-wrong-row.sh, c5.sh --table%s)'
          % (', and the <t>_word steps in Rocq' if '--rocq' in sys.argv[1:] else ''))
    return 0


if __name__ == '__main__':
    sys.exit(main())
