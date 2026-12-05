#!/usr/bin/env python3
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
"""Write audit/bridge/compose/PREMISES.md from PREMISES.md.in.

Every file:line reference of the inventory is an anchor in the template, resolved against the
tree the script runs in, so the line numbers cannot go stale:

  {{PATH#DECL}}                the line of the declaration DECL in audit/PATH
  {{PATH#DECL^^TEXT}}          the first line at or after DECL, before the next declaration,
                               that contains TEXT
  {{PATH#DECL^^TEXT^^END}}     the range from that line to the first line at or after it that
                               contains END
  {{PATH#^^TEXT}} ...          the same with no declaration: TEXT must occur on exactly one line
                               of the file
  {{:PATH#...}}                the same, written ":N" (the short form, the file named nearby)

In a table row (a line that starts with "| "), a short anchor must follow a cite of the same file:
the nearest earlier cite in the row is an anchor of PATH, or a plain text "Q.v" or "Q.lean" (":N"
or not) that PATH, written from the repository root (audit/PATH, or PATH without its leading
"../"), equals or ends with after a "/" (a plain "FieldMain.v" before {{:bridge/compose/FieldMain.v#..}}).
The script fails, naming the anchor, on a short anchor after another file's cite or first in its
row, which reads as a line of the wrong file.

A declaration is a line that starts (after blanks) with a Rocq or Lean keyword (Theorem,
Lemma, Corollary, Definition, Fixpoint, Inductive, Record, Hypothesis, Variable, Section,
theorem, def, structure, ...) followed by the name, or a Python "def NAME".  The script fails,
naming the anchor, on a missing file, a missing or ambiguous declaration (two declarations of
the name in the file) and a missing or ambiguous TEXT.  A declaration inside a Rocq block
"Module M." ... "End M." is named M.NAME, and DECL is the declaration of that full name when
there is one, else the one declaration whose name ends in .DECL (a module may repeat names of its file); a
declaration inside a Lean "namespace A.B" ... "end A.B" is named A.B.NAME the same way (where a
namespace repeats names of its file, DECL is then the full name).  It recomputes the counts line
(@COUNTS@): a row is "| <letter><digits> |", its fifth cell the status, counted by its first
word (DISCHARGED, SATISFIABLE, VACUOUS, OPEN or DELETED; "OPEN at a translation" is OPEN); a
status "as ..." repeats an earlier row and is counted apart.

Usage: premises.py           write PREMISES.md next to this file
       premises.py --check   exit 1 if PREMISES.md differs from what the template gives here
       premises.py --test    the anchor resolver's own cases
"""
import collections, os, re, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
AUDIT = os.path.normpath(os.path.join(HERE, '..', '..'))
KEYWORDS = ('Theorem|Lemma|Corollary|Definition|Fixpoint|CoFixpoint|Inductive|CoInductive|Record|Structure|'
            'Hypothesis|Hypotheses|Variable|Variables|Section|Module|Fact|Remark|Proposition|Example|'
            'Parameter|Axiom|Let|Instance|Class|Ltac|Notation|'
            'theorem|lemma|def|abbrev|structure|inductive|instance|class|axiom|opaque')
DECL = re.compile(r'^\s*(?:Local\s+|Global\s+|Program\s+|private\s+|protected\s+|noncomputable\s+)*(?:' + KEYWORDS +
                  r')\s+([A-Za-z_][A-Za-z0-9_\'.]*)')
MODULE = re.compile(r'^\s*Module\s+(?!Type\b)(?:Import\s+|Export\s+)?([A-Za-z_][A-Za-z0-9_\']*)\s*\.\s*$')
END = re.compile(r'^\s*End\s+([A-Za-z_][A-Za-z0-9_\']*)\s*\.')
NAMESPACE = re.compile(r'^namespace\s+([A-Za-z_][A-Za-z0-9_\'.]*)\s*$')
LEAN_END = re.compile(r'^end\s+([A-Za-z_][A-Za-z0-9_\'.]*)\s*$')
ANCHOR = re.compile(r'\{\{(:?)([^#{}]+)#([^{}^]*)((?:\^\^[^{}]*?)*)\}\}')
STATUSES = ('DISCHARGED', 'SATISFIABLE', 'VACUOUS', 'OPEN', 'DELETED')
# An anchor (groups 1-4, as ANCHOR) or a plain text cite PATH.v / PATH.lean, with or without ":N" (group 5;
# not the start of a longer word: `Values.val` is no cite).
CITE = re.compile(ANCHOR.pattern + r'|((?:\.\./)?[A-Za-z0-9_][A-Za-z0-9_./-]*\.(?:v|lean))(?![A-Za-z0-9_])(?::\d+)?')


class AnchorError(Exception):
    pass


def declarations(lines):
    """The (0-based line, name) of each declaration in LINES, M.NAME inside "Module M." ... "End M." (Rocq)
    or "namespace M" ... "end M" (Lean)."""
    decls, stack = [], []
    for i, l in enumerate(lines):
        if (m := DECL.match(l)):
            decls.append((i, '.'.join(stack + [m.group(1)])))
        if (m := MODULE.match(l) or NAMESPACE.match(l)):
            stack.append(m.group(1))
        elif (m := END.match(l) or LEAN_END.match(l)) and stack and stack[-1] == m.group(1):
            stack.pop()
    return decls


def resolve(lines, decl, texts, where):
    """The 1-based (start, end) lines of an anchor in LINES (a file's lines)."""
    decls = declarations(lines)
    if decl:
        at = [i for i, n in decls if n == decl] or [i for i, n in decls if n.endswith('.' + decl)]
        if not at:
            raise AnchorError(f'{where}: no declaration {decl}')
        if len(at) > 1:
            raise AnchorError(f'{where}: {len(at)} declarations {decl} (lines {", ".join(str(i + 1) for i in at)})')
        start = at[0]
        later = [i for i, _ in decls if i > start]
        stop = later[0] if later else len(lines)
        if not texts:
            return start + 1, start + 1
        hit = [i for i in range(start, stop) if texts[0] in lines[i]]
        if not hit:
            raise AnchorError(f'{where}: no line with {texts[0]!r} in {decl} (lines {start + 1}-{stop})')
        first = hit[0]
    else:
        if not texts:
            raise AnchorError(f'{where}: neither a declaration nor a text')
        hit = [i for i, l in enumerate(lines) if texts[0] in l]
        if len(hit) != 1:
            raise AnchorError(f'{where}: {len(hit)} lines with {texts[0]!r}, expected 1')
        first = hit[0]
    if len(texts) == 1:
        return first + 1, first + 1
    if len(texts) > 2:
        raise AnchorError(f'{where}: more than two texts')
    end = [i for i in range(first, len(lines)) if texts[1] in lines[i]]
    if not end:
        raise AnchorError(f'{where}: no line with {texts[1]!r} after line {first + 1}')
    return first + 1, end[0] + 1


def from_root(path):
    """An anchor's PATH (relative to audit/) written from the repository root."""
    return path[3:] if path.startswith('../') else 'audit/' + path


def names(prev, q):
    """PREV (an anchor's path from the root, or a plain cite) names the file of the plain cite or path Q."""
    return prev == q or prev.endswith('/' + q)


def short_after_other(template):
    """The short anchors of the table rows whose nearest earlier cite in the row is another file's, or that
    come first in their row."""
    bad = []
    for line in template.split('\n'):
        if not line.startswith('| '):
            continue
        prev = None
        for m in CITE.finditer(line):
            if m.group(2) is not None:
                path = from_root(m.group(2))
                if m.group(1) and (prev is None or not names(path, prev)):
                    bad.append(f'{m.group(0)} after {"a cite of " + prev if prev else "no cite"} '
                               f'(row {line.split("|")[1].strip()})')
                prev = path
            elif prev is None or not names(prev, m.group(5)):
                prev = m.group(5)
    return bad


def render(template, read):
    bad = short_after_other(template)
    if bad:
        raise AnchorError(f'{len(bad)} short anchors after another file\'s cite: {"; ".join(bad[:3])}')
    cache = {}

    def sub(m):
        short, path, decl, rest = m.group(1), m.group(2), m.group(3), m.group(4)
        texts = rest.split('^^')[1:] if rest else []
        where = m.group(0)
        if path not in cache:
            cache[path] = read(path)
        if cache[path] is None:
            raise AnchorError(f'{where}: no file audit/{path}')
        a, b = resolve(cache[path], decl, texts, where)
        n = str(a) if a == b else f'{a}-{b}'
        return ':' + n if short else f'{path}:{n}'

    out = ANCHOR.sub(sub, template)
    left = re.findall(r'\{\{.*?\}\}', out)
    if left:
        raise AnchorError(f'unparsed anchors: {left[:3]}')
    c = collections.Counter()
    other = 0
    for line in out.split('\n'):
        if re.match(r'\| [A-Z][0-9]+ \|', line):
            st = line.split('|')[5].strip().split(' ')[0]
            if st in STATUSES:
                c[st] += 1
            else:
                other += 1
    total = sum(c[s] for s in STATUSES if s != 'DELETED')
    counts = (f'{total} premises: {c["DISCHARGED"]} DISCHARGED, {c["SATISFIABLE"]} SATISFIABLE, '
              f'{c["VACUOUS"]} VACUOUS, {c["OPEN"]} OPEN; {c["DELETED"]} DELETED; {other} more rows repeat the '
              f'premises of earlier rows (status "as ...")')
    return out.replace('@COUNTS@', counts), counts


def read_audit(path):
    p = os.path.join(AUDIT, path)
    if not os.path.isfile(p):
        return None
    with open(p, encoding='utf-8') as f:
        return f.read().split('\n')


def test():
    lines = ['(** doc *)', 'Lemma a: True.', 'Proof. exact I. Qed.', 'Theorem b x :', '  x = x ->',
             '  P x ->', '  Q x.', 'Proof. Qed.', 'Lemma a2: True.']
    rd = {'f.v': lines}.get
    ok = True
    for t, want in (('{{f.v#b}}', 'f.v:4'), ('{{f.v#b^^P x}}', 'f.v:6'), ('{{f.v#b^^x = x^^Q x}}', 'f.v:5-7'),
                    ('{{:f.v#a}}', ':2'), ('{{f.v#^^exact I}}', 'f.v:3')):
        got = render(t, rd)[0]
        if got != want:
            print(f'premises.py --test: {t} gave {got}, expected {want}'); ok = False
    for t in ('{{f.v#c}}', '{{f.v#a^^P x}}', '{{f.v#^^Qed}}', '{{g.v#a}}'):
        try:
            render(t, rd)
            print(f'premises.py --test: {t} was accepted'); ok = False
        except AnchorError:
            pass
    dup = {'f.v': lines + ['Lemma a: False.']}.get
    try:
        render('{{f.v#a}}', dup)
        print('premises.py --test: an ambiguous declaration was accepted'); ok = False
    except AnchorError:
        pass
    mod = {'f.v': lines + ['Module M.', '  Lemma a: False.', '  Module Import N.', '    Lemma b: True.', '  End N.',
                           '  Lemma c: True.', 'End M.', 'Lemma d: True.']}.get
    for t, want in (('{{f.v#a}}', 'f.v:2'), ('{{f.v#M.a}}', 'f.v:11'), ('{{f.v#M.N.b}}', 'f.v:13'),
                    ('{{f.v#M.c}}', 'f.v:15'), ('{{f.v#c}}', 'f.v:15'), ('{{f.v#N.b}}', 'f.v:13'),
                    ('{{f.v#d}}', 'f.v:17')):
        got = render(t, mod)[0]
        if got != want:
            print(f'premises.py --test: {t} gave {got}, expected {want}'); ok = False
    for t in ('{{f.v#N.a}}', '{{f.v#M.d}}'):
        try:
            render(t, mod)
            print(f'premises.py --test: {t} was accepted'); ok = False
        except AnchorError:
            pass
    lean = {'f.lean': ['namespace T.E', 'theorem x : True := trivial', 'section', 'theorem y : True := trivial', 'end',
                       'end T.E', 'namespace T.Old.E', 'theorem x : True := trivial', 'end T.Old.E',
                       'theorem z : True := trivial']}.get
    for t, want in (('{{f.lean#T.E.x}}', 'f.lean:2'), ('{{f.lean#T.Old.E.x}}', 'f.lean:8'), ('{{f.lean#y}}', 'f.lean:4'),
                    ('{{f.lean#z}}', 'f.lean:10')):
        got = render(t, lean)[0]
        if got != want:
            print(f'premises.py --test: {t} gave {got}, expected {want}'); ok = False
    for t in ('{{f.lean#x}}', '{{f.lean#E.x}}', '{{f.lean#T.E.z}}'):
        try:
            render(t, lean)
            print(f'premises.py --test: {t} was accepted'); ok = False
        except AnchorError:
            pass
    rows = {'f.v': lines, 'g.v': ['Lemma x: True.'], '../h/f.v': lines}.get
    for t, want in (('| row | {{f.v#a}}, {{:f.v#b}} |', '| row | f.v:2, :4 |'),
                    ("| row | f.v's `a` ({{:f.v#a}}) |", "| row | f.v's `a` (:2) |"),
                    ('| row | h/f.v{{:../h/f.v#b}} |', '| row | h/f.v:4 |'),
                    ('| row | {{g.v#x}}, audit/f.v:9, {{:f.v#b}} |', '| row | g.v:1, audit/f.v:9, :4 |'),
                    ('| row | {{f.v#a}}, f.v, {{:f.v#b}} |', '| row | f.v:2, f.v, :4 |'),
                    ('| row | {{f.v#a}}, `Values.val`, {{:f.v#b}} |', '| row | f.v:2, `Values.val`, :4 |'),
                    ('see {{g.v#x}} and {{:f.v#a}}', 'see g.v:1 and :2')):
        got = render(t, rows)[0]
        if got != want:
            print(f'premises.py --test: {t} gave {got}, expected {want}'); ok = False
    for t in ('| row | {{f.v#a}}, {{:g.v#x}} |', '| row | {{:f.v#a}} |', '| row | {{f.v#a}}, g.v, {{:f.v#b}} |',
              '| row | {{g.v#x}}, sub/f.v:9, {{:f.v#b}} |', '| row | {{f.v#a}} | {{g.v#x}} ({{:f.v#b}}) |',
              '| row | g/f.v{{:../h/f.v#b}} |'):
        try:
            render(t, rows)
            print(f'premises.py --test: {t} was accepted'); ok = False
        except AnchorError:
            pass
    print('premises.py --test: ' + ('ok, 38 cases' if ok else 'FAILED'))
    return 0 if ok else 1


def main(argv):
    if argv[1:] == ['--test']:
        return test()
    with open(os.path.join(HERE, 'PREMISES.md.in'), encoding='utf-8') as f:
        template = f.read()
    try:
        out, counts = render(template, read_audit)
    except AnchorError as e:
        print(f'premises.py: FAILED: {e}')
        return 1
    target = os.path.join(HERE, 'PREMISES.md')
    if argv[1:] == ['--check']:
        with open(target, encoding='utf-8') as f:
            have = f.read()
        if have != out:
            fd, tmp = tempfile.mkstemp(suffix='.md')
            with os.fdopen(fd, 'w', encoding='utf-8') as f:
                f.write(out)
            print(f'premises.py --check: FAILED, PREMISES.md is not what PREMISES.md.in gives at this tree '
                  f'(the generated file: {tmp}; regenerate with premises.py)')
            return 1
        print(f'premises.py --check: ok, {counts}')
        return 0
    if argv[1:]:
        print(__doc__)
        return 2
    with open(target, 'w', encoding='utf-8') as f:
        f.write(out)
    print(f'premises.py: wrote PREMISES.md, {counts}')
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
