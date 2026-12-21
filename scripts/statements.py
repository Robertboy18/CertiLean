#!/usr/bin/env python3
"""Statement-diff gate: the declarations of a base that a head deletes or restates.

    python3 scripts/statements.py BASE.tsv HEAD.tsv [--exceptions FILE]... [--allow-kept]

BASE.tsv and HEAD.tsv are written by scripts/Statements.lean (one `name<TAB>kind<TAB>type` line per declaration
under `CertiLean`, types pretty-printed with full names and normalized universe names). Lists every base declaration
that is gone at the head or whose type changed, unless the head has a declaration of the old type under the old name
(of any kind), or the name is listed in an exceptions file (default scripts/statements-exceptions.txt; one
`name: reason` line per accepted change, `#` starts a comment; `--exceptions` can be given more than once). The
exception of a deleted inductive type or structure also accepts the deletion of what Lean generates for it (`made`):
its constructors, recursors and projections, `T.casesOn`, `T.recOn`, `T.below`, `T.brecOn`, `T.noConfusion`,
`T.ctorIdx` and the like, and `T.c.injEq`, `T.c.inj`, `T.c.sizeOf_spec` and `T.c.elim` of a constructor `T.c`; the
exception of an inductive type or structure whose type or constructors changed accepts in the same way the changed
types of what Lean generates for it, read from the head. Every other deleted or changed declaration in its namespace
needs its own line. A projection is one only when the dump marks it with the kind `projection`, as Statements.lean
does: in a dump without that kind, each projection of a deleted structure needs its own line. Exits with status 1
when the list is not empty, or when an exception names no deleted or changed declaration; with `--allow-kept`, for a
base older than the one the exceptions were written for, such an exception is listed and does not fail. Standard
library only."""
import argparse, os, re, sys

# What Lean generates on demand (congruence lemmas of matchers and constructors, `noConfusionType`): left out of the
# comparison, as scripts/Statements.lean leaves it out of the dumps it writes now.
GENERATED = re.compile(r'\.(congr_simp|noConfusionType|congr_eq_\d+)$')

# What Lean generates for an inductive type `T`, as `T.<s>` (and `T.brecOn.go`, `T.brecOn.eq`), and for its
# constructor `T.c`, as `T.c.<s>`.
TYPE_MADE = {'rec', 'casesOn', 'recOn', 'below', 'ibelow', 'brecOn', 'binductionOn', 'noConfusion', 'noConfusionType',
             'ctorIdx', 'ctorElim', 'ctorElimType'}
CTOR_MADE = {'injEq', 'inj', 'sizeOf_spec', 'elim', 'noConfusion'}


def made(base, t, n):
    """Lean generated `n` for the inductive type or structure `t`, from the kinds of the dump `base`."""
    kind = base[n][0]
    parent, _, last = n.rpartition('.')
    if kind in ('constructor', 'recursor') or (kind == 'projection' and parent == t):
        return True
    if parent == t:
        return last in TYPE_MADE
    if parent in (f'{t}.brecOn', f'{t}.below', f'{t}.ibelow'):
        return last in ('go', 'eq')
    return parent.rpartition('.')[0] == t and base.get(parent, ('',))[0] == 'constructor' and last in CTOR_MADE


def load(path):
    out = {}
    for line in open(path, encoding='utf-8'):
        name, kind, typ = line.rstrip('\n').split('\t', 2)
        if not GENERATED.search(name):
            out[name] = (kind, typ)
    return out


def exceptions(paths):
    out = {}
    for path, n, line in ((p, n, line) for p in paths if os.path.exists(p)
                          for n, line in enumerate(open(p, encoding='utf-8'), 1)):
        line = line.split('#', 1)[0].strip()
        if not line:
            continue
        name, sep, reason = line.partition(':')
        if not sep or not reason.strip():
            sys.exit(f'{path}:{n}: an exception is `name: reason`')
        out[name.strip()] = reason.strip()
    return out


def compare(base, head, accepted):
    """The declarations of the dump `base` that the dump `head` deletes and those whose type it changes, those of them
    that Lean generated for an accepted type, and the unaccepted ones, under the exceptions `accepted`."""
    gone = sorted(n for n in base if n not in head)
    changed = sorted(n for n in base if n in head and head[n][1] != base[n][1])

    def owner(types, n):
        parts = n.split('.')
        return next((p for p in ('.'.join(parts[:i]) for i in range(len(parts) - 1, 0, -1)) if p in types), None)

    def generated(dump, names):
        """The declarations of `names` that Lean generated for an accepted inductive type of `names`, read from
        `dump`."""
        types = {n for n in names if n in accepted and dump[n][0] == 'inductive'}
        return {n for n in names if n not in accepted and owner(types, n) and made(dump, owner(types, n), n)}

    inner = generated(base, gone) | generated(head, changed)
    return gone, changed, inner, [n for n in gone + changed if n not in accepted and n not in inner]


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('base')
    ap.add_argument('head')
    ap.add_argument('--exceptions', action='append')
    ap.add_argument('--allow-kept', action='store_true')
    a = ap.parse_args()
    paths = a.exceptions or [os.path.join(os.path.dirname(os.path.abspath(__file__)), 'statements-exceptions.txt')]
    base, head, accepted = load(a.base), load(a.head), exceptions(paths)
    gone, changed, inner, bad = compare(base, head, accepted)
    added = sum(n not in base for n in head)
    print(f'base {len(base)} declarations, head {len(head)}: {len(gone)} gone, {len(changed)} with a changed type, '
          f'{added} added')
    for n in sorted(set(gone + changed) & set(accepted)):
        print(f'  accepted {n}: {accepted[n]}')
    if inner:
        print(f'  accepted {len(inner)} declarations that Lean generated for deleted or changed types')
    for n in bad:
        if n in gone:
            print(f'  gone {base[n][0]} {n} : {base[n][1][:300]}')
            continue
        # The two types from a little before their first difference.
        old, new = base[n][1], head[n][1]
        i = next((i for i, (x, y) in enumerate(zip(old, new)) if x != y), min(len(old), len(new)))
        start = max(0, i - 100)
        cut = lambda s: ('...' if start else '') + s[start:i + 200] + ('...' if len(s) > i + 200 else '')
        print(f'  changed {base[n][0]} {n} : {cut(old)}')
        print(f'    now {head[n][0]} : {cut(new)}')
    stale = sorted(set(accepted) - set(gone) - set(changed))
    for n in stale:
        print(f'  exception for a declaration that is kept: {n}')
    print(f'unaccepted: {len(bad)}')
    sys.exit(1 if bad or (stale and not a.allow_kept) else 0)


if __name__ == '__main__':
    main()
