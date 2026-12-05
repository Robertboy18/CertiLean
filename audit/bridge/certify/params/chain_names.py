#!/usr/bin/env python3
# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Authors: Robert Joseph George
"""chain_names.py: which of the names a ReleaseBox file takes
from CertBox.BoxImport a Rocq import chain declares, read from the chain's own Lean Import lines,
before any Rocq compile.

  chain_names.py [--list FILE] ROCQDIR LAST STEPDIR NAME...

ROCQDIR holds the chain's files S000.v .. LAST.v (each Requires the one before it), STEPDIR the step
whose ImportStep.v the chain is compiled over.  The declared names are those of every declaration
on the lines that a `Lean Import "F" a b.` (the plugin's lines a .. b-1; without b, to the end of F)
of ImportStep.v, the chain's files or a file they Load reads, plus the Rocq-defined names
(Definition, Lemma, ...) of those files.  A Lean name is mapped to its Rocq identifier as the
rocq-lean-import plugin does (leanName.ml: each component through Unicode.ascii_of_ident and the
`toclean` table, joined with `_`); an inductive declares its types, constructors and recursors.
Prints one line per NAME: `ok NAME <- <Lean name> (F:line)` or `MISSING NAME`, then a summary line.
--list FILE also writes every declared Rocq identifier, one per line.  Exit 0 if every NAME is
declared, 1 if some is not, 2 on a missing or unreadable file.

The check is the one a compile of BoxImport.v (`Require Export CertBox.LAST.` plus `Abbreviation x
:= x.` per name) would make, without the compile: a name it reports MISSING is not a constant of
the chain or the step, so that compile fails.  It does not show that a name it reports ok is the
constant the ReleaseBox file means (the Rocq-side compile and its Print Assumptions do that).
"""
import json, os, re, sys

TOCLEAN = [('@', '__at__'), ('?', '__q'), ('!', '__B'), ('#', '__hash'), ('$', '__dollar'),
           ('%', '__pct'), ('&', '__amp'), ('\\', '__bs'), ('/', '__fs'), ('^', '__v'),
           ('(', '__o'), (')', '__c'), ('*', '__star'), ('+', '__plus'), (',', '__comma'),
           ('-', '__dash'), ('.', '__dot'), (':', '__co'), (';', '__semi'), ('<', '__lt'),
           ('=', '__eq'), ('>', '__gt'), ('[', '__lbrack'), (']', '__rbrack'), ('{', '__lbrace'),
           ('|', '__bar'), ('}', '__rbrace'), ('~', '__tilde')]


def die(msg):
    """Exit 2 (a missing or unreadable file, or bad arguments), never 1 (some NAME missing)."""
    sys.stderr.write(msg.rstrip('\n') + '\n')
    sys.exit(2)


def ascii_of_ident(s):
    """Rocq's Unicode.ascii_of_ident: a non-ASCII character as _UU<hex4>_, an `_UU` as `_UUU`."""
    if all(ord(c) < 128 for c in s) and '_UU' not in s:
        return s
    out, i = [], 0
    while i < len(s):
        if ord(s[i]) >= 128:
            out.append('_UU%04x_' % ord(s[i])); i += 1
        elif s.startswith('_UU', i):
            out.append('_UUU'); i += 3
        else:
            out.append(s[i]); i += 1
    return ''.join(out)


def clean(component):
    s = ascii_of_ident(component)
    for c, r in TOCLEAN:
        s = r.join(s.split(c))
    return s


IMPORT = re.compile(r'^\s*(?:Time\s+)?Lean Import "([^"]*)"(?:\s+(\d+))?(?:\s+(\d+))?\s*\.')
LOAD = re.compile(r'^\s*Load "([^"]*)"\s*\.')
ROCQDEF = re.compile(r'^\s*(?:#\[[^\]]*\]\s*)?(?:Local\s+|Global\s+)?(?:Definition|Lemma|Theorem|Fixpoint|'
                     r'CoFixpoint|Inductive|CoInductive|Record|Structure|Class|Instance|Corollary|Fact|Remark|'
                     r'Abbreviation|Notation|Axiom|Parameter)\s+([A-Za-z_][A-Za-z0-9_\']*)')


def scan(path, ranges, rocqdefs, seen):
    """The Lean Import ranges and Rocq-defined names of PATH and the files it Loads."""
    path = os.path.normpath(path)
    if path in seen:
        return
    seen.add(path)
    if not os.path.isfile(path):
        die('chain_names: no %s' % path)
    d = os.path.dirname(path)
    for line in open(path, encoding='utf-8', errors='replace'):
        m = IMPORT.match(line)
        if m:
            f = os.path.normpath(os.path.join(d, m.group(1)))
            a = int(m.group(2)) if m.group(2) else 1
            b = int(m.group(3)) if m.group(3) else None
            ranges.setdefault(f, []).append((a, b, path))
            continue
        m = LOAD.match(line)
        if m:
            scan(os.path.join(d, m.group(1)), ranges, rocqdefs, seen)
            continue
        m = ROCQDEF.match(line)
        if m:
            rocqdefs.setdefault(m.group(1), path)


def declared(f, rs, out):
    """Add to OUT the Rocq identifier of every declaration on the lines RS of the NDJSON file F."""
    if not os.path.isfile(f):
        die('chain_names: no %s' % f)
    comps = {0: ()}
    def inr(ln):
        return any(a <= ln and (b is None or ln < b) for a, b, _ in rs)
    def put(i, ln, what):
        c = comps.get(i)
        if c is None:
            return
        rid = '_'.join(clean(x) for x in c)
        out.setdefault(rid, ('.'.join(c), '%s:%d' % (f, ln), what))
    with open(f, encoding='utf-8') as h:
        for ln, l in enumerate(h, 1):
            if l.startswith('{"in"'):
                d = json.loads(l)
                if 'str' in d:
                    comps[d['in']] = comps.get(d['str']['pre'], ()) + (d['str']['str'],)
                else:
                    comps[d['in']] = comps.get(d['num']['pre'], ()) + (str(d['num']['i']),)
                continue
            if l[2:4] in ('ap', 'ie', 'fo', 'co', 'bv', 'la', 'le', 'pr', 'so', 'il', 'na', 'st', 'md',
                          'me'):
                if not l.startswith(('{"def"', '{"thm"', '{"opaque"', '{"axiom"', '{"quot"',
                                     '{"inductive"')):
                    continue
            if not inr(ln):
                continue
            d = json.loads(l)
            k = next(iter(d))
            v = d[k]
            if k == 'inductive':
                for t in v.get('types', []):
                    put(t['name'], ln, 'inductive')
                for t in v.get('ctors', []):
                    put(t['name'], ln, 'constructor')
                for t in v.get('recs', []):
                    put(t['name'], ln, 'recursor')
            elif isinstance(v, dict) and 'name' in v:
                put(v['name'], ln, k)


def main(argv):
    lst = None
    if argv[:1] == ['--list']:
        lst, argv = argv[1], argv[2:]
    if len(argv) < 3:
        die(__doc__)
    rocqdir, last, stepdir, names = argv[0], argv[1], argv[2], argv[3:]
    m = re.fullmatch(r'S(\d+)', last)
    if not m:
        die('chain_names: LAST %s is not S<n>' % last)
    ranges, rocqdefs, seen = {}, {}, set()
    scan(os.path.join(stepdir, 'ImportStep.v'), ranges, rocqdefs, seen)
    n = int(m.group(1))
    for k in range(n + 1):
        scan(os.path.join(rocqdir, 'S%03d.v' % k), ranges, rocqdefs, seen)
    out = {}
    for f in sorted(ranges):
        declared(f, ranges[f], out)
    for x, p in rocqdefs.items():
        out.setdefault(x, ('(Rocq)', p, 'rocq'))
    if lst:
        with open(lst, 'w') as h:
            for x in sorted(out):
                h.write('%s %s %s %s\n' % (x, out[x][0], out[x][2], out[x][1]))
    miss = [x for x in names if x not in out]
    for x in names:
        if x in out:
            print('ok %s <- %s %s (%s)' % (x, out[x][2], out[x][0], out[x][1]))
        else:
            print('MISSING %s' % x)
    print('chain_names: %d of %d names declared; %d identifiers from %d Lean Import lines of %d NDJSON '
          'files and %d Rocq definitions in %d files (ImportStep.v, S000..%s and their Loaded files)%s'
          % (len(names) - len(miss), len(names), len(out), sum(len(r) for r in ranges.values()),
             len(ranges), len(rocqdefs), len(seen), last,
             ('; missing: ' + ' '.join(miss)) if miss else ''))
    return 1 if miss else 0


if __name__ == '__main__':
    try:
        rc = main(sys.argv[1:])
    except Exception as e:  # an unreadable or malformed file: exit 2, never the MISSING code 1
        die('chain_names: %s: %s' % (type(e).__name__, e))
    sys.exit(rc)
