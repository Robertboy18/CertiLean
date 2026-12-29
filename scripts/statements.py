#!/usr/bin/env python3
"""Statement-diff gate: the declarations of a base that a head deletes or restates.

    python3 scripts/statements.py BASE.tsv HEAD.tsv [--base-commit REV] [--exceptions FILE]...
                                  [--allow-kept] [--approve]

BASE.tsv and HEAD.tsv are written by scripts/Statements.lean: one line per declaration under `CertiLean` with its kind,
its printed type, a digest of its kernel type and, for a definition whose values are propositions, a digest of its body
and the place of its source. Lists every base declaration that is gone at the head or whose type or body changed, or
that became an axiom or an opaque constant, unless the name is listed in an exceptions file (default
scripts/statements-exceptions.txt; one `name: reason` line per accepted change, `#` starts a comment; `--exceptions` can
be given more than once). The reason for a declaration that is gone starts with the word `deleted`, and the reason for a
changed statement does not: a line that was written when a theorem was restated does not accept its deletion later.

The digests decide whether a statement changed, so a change that the printed type hides counts, and a change of notation
does not. A declaration that becomes an inductive type, a constructor or a field, or stops being one, counts as changed.
So does an inductive type that has a new constructor: a theorem with a premise of this type gets stronger then, and one
with a conclusion of this type gets weaker. A constructor that is gone, and one with another type, counts by itself.

A dump of an older release has no digests (its lines have three fields). Such a base is compared by the printed types.
They hide universes, implicit arguments and each argument that equals its default value, so the script does not see a
change of these alone: somebody has to find such changes in the source and to write a line for each. A declaration with
a line counts as changed then, also when it prints as before, and needs an approval like the others. The definitions of
such a base whose values are propositions are also compared by the text of their source, which `--base-commit` finds at
the commit of the base; the head is read from the tree of this script or from `--root`. The old text is that of the
definition with the same full name, by the namespaces that are open there. A definition without one counts as changed,
so a definition of a macro or of a `where` needs a reason. The comparison of the texts leaves out comments, blank lines
and blanks at the end of a line, and nothing else (`normal`). The text does not show that a name in it means something
else now. The digests depend on the hash functions of Lean, so a base of another toolchain (`lean-toolchain` at
`--base-commit`) is compared in this way too. The output says how many declarations were.

A reason for a changed statement accepts one new statement only, the approved one: scripts/statements-approved.txt (next
to the first exceptions file) has a digest of its kind, type and body, and for an inductive type also of what Lean
generates for it. When the statement changes again, the gate fails until someone has read the new one and runs the
script with `--approve`, which prints every statement that it approves and writes the digests. The exception of a
deleted inductive type or structure also accepts the deletion of what Lean generated for it (`made`): its own
constructors, recursors and projections, and the declarations that the dump marks as `generated`. The exception of an
inductive type or structure whose own type changed accepts in the same way the changed types of what Lean generated for
it, read from the head, and the output has its changed constructors and fields before and now. The exception of a type
that only gains constructors accepts the changed recursors and not a change of an old constructor: this one needs its
own line, as every other deleted or changed declaration in the namespace does, also another inductive type there and its
constructors. In a dump without digests the names tell what Lean generated: recursors, `T.casesOn`, `T.recOn`,
`T.below`, `T.brecOn`, `T.noConfusion`, `T.ctorIdx` and the like, and `T.c.injEq`, `T.c.inj`, `T.c.sizeOf_spec` and
`T.c.elim` of a constructor `T.c`; a projection is one only when the dump marks it with the kind `projection`, as
Statements.lean does.

Exits with status 1 when the list is not empty, or when an exception names no deleted or changed declaration; with
`--allow-kept`, for a base older than the one the exceptions were written for, such an exception is listed and does not
fail. Standard library only, and git for `--base-commit`."""
import argparse, hashlib, io, os, re, subprocess, sys, tarfile
from collections import namedtuple

# How the reason for a declaration that is gone starts, and no other reason.
DELETED = re.compile(r'deleted\b')

# What Lean generates for an inductive type `T`, as `T.<s>` (and `T.brecOn.go`, `T.brecOn.eq`), and for its
# constructor `T.c`, as `T.c.<s>`.
TYPE_MADE = {'rec', 'casesOn', 'recOn', 'below', 'ibelow', 'brecOn', 'binductionOn', 'noConfusion', 'noConfusionType',
             'ctorIdx', 'ctorElim', 'ctorElimType'}
CTOR_MADE = {'injEq', 'inj', 'sizeOf_spec', 'elim', 'noConfusion'}

# A line of a dump: the kind and the printed type of a declaration, the digests of its type and of its body, and its
# place `file:first-last`. A dump of an older release has no digests and no places.
Row = namedtuple('Row', 'kind type digest body place', defaults=('', '', ''))


# A name, as what stands before its last component and this component.
LAST = re.compile(r'(.*)\.(«[^»]*»|[^.»]*)')


def split(name):
    """What stands before the last component of `name`, and this component. A dot inside `«»` separates nothing."""
    found = LAST.fullmatch(name)
    return found.groups() if found else ('', name)


def made(base, t, n):
    """Lean generated `n` for the inductive type or structure `t`, from the kinds of the dump `base`, or from the name
    when the dump has no digests."""
    kind = base[n].kind
    parent, last = split(n)
    if kind in ('constructor', 'recursor', 'projection'):
        return parent == t
    if kind == 'generated':
        return parent in (t, f'{t}.brecOn')
    if base[n].digest:
        return False
    if parent == t:
        return last in TYPE_MADE
    if parent in (f'{t}.brecOn', f'{t}.below', f'{t}.ibelow'):
        return last in ('go', 'eq')
    constructor = split(parent)[0] == t and parent in base and base[parent].kind == 'constructor'
    return constructor and last in CTOR_MADE


def load(path):
    out = {}
    with open(path, encoding='utf-8') as rows:
        for line in rows:
            name, *fields = line.rstrip('\n').split('\t')
            out[name] = Row(*fields)
    return out


def exceptions(paths):
    out = {}
    for path in paths:
        if not os.path.exists(path):
            continue
        with open(path, encoding='utf-8') as rows:
            for n, line in enumerate(rows, 1):
                line = line.split('#', 1)[0].strip()
                if not line:
                    continue
                name, sep, reason = line.partition(':')
                if not sep or not reason.strip():
                    sys.exit(f'{path}:{n}: an exception is `name: reason`')
                out[name.strip()] = reason.strip()
    return out


def stated(row):
    """What `row` states: the digests, or the printed type when the dump has none."""
    return (row.kind, row.digest, row.body) if row.digest else (row.kind, row.type)


def digests(head, names):
    """A digest of the statement that the dump `head` has for each of `names`: of its kind, type and body, and for an
    inductive type also of what Lean generated for it."""
    parts = {n: [(n, *stated(head[n]))] for n in names}
    types = {n for n in names if head[n].kind == 'inductive'}
    if types:
        for m in head:
            t = m
            while t := split(t)[0]:
                if t in types and made(head, t, m):
                    parts[t].append((m, *stated(head[m])))
    return {n: hashlib.sha256('\n'.join('\t'.join(row) for row in sorted(rows)).encode()).hexdigest()[:16]
            for n, rows in parts.items()}


def approvals(path):
    """The digests of the approved statements in the file `path`, by name."""
    if not os.path.exists(path):
        return {}
    with open(path, encoding='utf-8') as rows:
        return dict(line.split() for line in rows if line.strip() and not line.startswith('#'))


# ---- The source of definitions, for a base without digests

# The start of a comment, a line comment, a literal or a name in `«»`. A raw string has the same `#` on both sides.
TOKEN = re.compile(r'''/-|--[^\n]*|(?<![\w'!?.])r(#*)".*?"\1|"(?:\\.|[^"\\])*"|'''
                   r'''(?<![\w'!?])'(?:\\(?:x\w\w|u\w{4}|.)|[^\\'])'|«[^»]*»''', re.S)
EDGE = re.compile(r'/-|-/')
# What stands before the name of a definition, and its name.
MODIFIERS = r'(?:@\[[^\]]*\]\s*|(?:private|protected|public|meta|noncomputable|nonrec|scoped|local)\s+)*'
HEAD = re.compile(rf'\s*{MODIFIERS}(?:def|abbrev|instance)\s+')
NAME = re.compile(rf'({HEAD.pattern})((?:«[^»]*»|[^\s«({{\[:])+)')
# A line that opens a scope or ends one, with the name of the scope, and a part of such a name.
SCOPE = re.compile(r'\s*(?:@\[[^\]]*\]\s*|(?:public|meta|noncomputable)\s+)*(namespace|section|mutual|end)\b\s*'
                   r'((?:«[^»]*»|[^\s«])*)')
PART = re.compile(r'(?:«[^»]*»|[^.«])+')
# A line that starts a command: at the start of the line, or behind blanks for a declaration in a `mutual` block. A line
# that starts with another word belongs to the command before it.
COMMAND = re.compile(r'(?:@\[|#|(?:private|protected|public|meta|noncomputable|nonrec|scoped|local|partial|unsafe|def|'
                     r'abbrev|instance|theorem|lemma|example|structure|class|inductive|axiom|opaque|mutual|end|'
                     r'namespace|section|open|variable|universe|set_option|attribute|export|deriving|omit|include|'
                     r'notation|infix[lr]?|prefix|postfix|syntax|declare_syntax_cat|macro|macro_rules|elab|elab_rules|'
                     r'initialize|run_cmd|run_meta)\b)|\s+(?:@\[|(?:private|protected|noncomputable|nonrec|def|abbrev|'
                     r'instance|theorem|lemma|structure|class|inductive|mutual|end)\b)')


def tokens(text):
    """The start, the end and the first character of each comment, each literal and each name in `«»` of the Lean source
    `text`. Only a comment starts with `/` or `-`. Comments may be nested."""
    at = 0
    while found := TOKEN.search(text, at):
        at, depth = found.end(), found.group() == '/-'
        while depth:
            edge = EDGE.search(text, at)
            depth, at = (depth + (1 if edge.group() == '/-' else -1), edge.end()) if edge else (0, len(text))
        yield found.start(), at, text[found.start()]


def covered(text, by):
    """The character `by` in place of each one of `text`. The line breaks stay."""
    return re.sub(r'[^\n]', by, text)


def masked(text):
    """The Lean source `text` with a blank for each character of a comment and `_` for each one of a literal."""
    out, at = [], 0
    for start, end, first in tokens(text):
        token = text[start:end]
        out += [text[at:start], token if first == '«' else covered(token, ' ' if first in '/-' else '_')]
        at = end
    return ''.join(out) + text[at:]


def normal(text):
    """The definition in the Lean source `text`, from its name on, or `None` when `text` is no definition. Only what
    does not change it is left out: comments, blank lines and blanks at the end of a line. The other lines keep their
    indentation, which can decide to which `match` a case belongs, and a literal stays as it is. A string with a `{` may
    have terms inside, with literals of their own, so all that follows it stays as it is."""
    out, held, at = [], [], 0
    for start, end, first in tokens(text):
        if start < at:
            break
        if first in '/-':
            out += [text[at:start], covered(text[start:end], ' ')]
        else:
            end = len(text) if first == '"' and '{' in text[start:end] else end
            out += [text[at:start], f'\0{len(held)}\0']
            held.append(text[start:end].rstrip())
        at = end
    text = ''.join(out) + text[at:]
    if not (found := HEAD.match(text)):
        return None
    lines = '\n'.join(filter(None, (line.rstrip() for line in text[found.end():].split('\n'))))
    return re.sub('\0(\\d+)\0', lambda mark: held[int(mark.group(1))], lines)


def definitions(file):
    """The full name and the text of each definition of the Lean source `file`. The namespaces that are open at a
    definition stand before its name. Its text ends before the next command. A private definition has another name in a
    dump and is left out."""
    scopes, lines, seen = [], file.split('\n'), masked(file).split('\n')
    starts = [at for at, line in enumerate(seen) if COMMAND.match(line)]
    for at, last in zip(starts, [*starts[1:], len(lines)]):
        if found := SCOPE.match(seen[at]):
            word, name = found.groups()
            parts = PART.findall(name) if word != 'mutual' else []
            if word == 'end':
                del scopes[max(0, len(scopes) - max(1, len(parts))):]
            else:
                scopes += parts if word == 'namespace' else [''] * max(1, len(parts))
        elif (found := NAME.match(seen[at])) and 'private' not in found.group(1).split():
            name = found.group(2).rstrip('.')
            name = name[7:] if name.startswith('_root_.') else '.'.join([*filter(None, scopes), name])
            while not seen[last - 1].strip():
                last -= 1
            yield name, '\n'.join(lines[at:last])


class Sources:
    """The definitions in the Lean files of a commit, by their full names."""

    def __init__(self, root, commit):
        command = ['git', '-C', root, 'archive', commit, '*.lean']
        tar = subprocess.run(command, stdout=subprocess.PIPE, check=True).stdout
        self.named = {}
        with tarfile.open(fileobj=io.BytesIO(tar)) as archive:
            for member in filter(tarfile.TarInfo.isfile, archive):
                for name, text in definitions(archive.extractfile(member).read().decode()):
                    self.named.setdefault(name, []).append((member.name, text))

    def find(self, name):
        """The path and the text of each definition with the full name `name`."""
        return self.named.get(name, [])

    def has(self, name, text):
        """The commit defines `name`, and `text`, in the form of `normal`, is that definition."""
        return bool(self.find(name)) and all(normal(old) == text for _, old in self.find(name))


def toolchain(root, commit=None):
    """The Lean toolchain that the tree `root` names, or that its commit `commit` names."""
    if commit:
        command = ['git', '-C', root, 'show', f'{commit}:lean-toolchain']
        return subprocess.run(command, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL).stdout.decode().strip()
    path = os.path.join(root, 'lean-toolchain')
    if not os.path.exists(path):
        return ''
    with open(path, encoding='utf-8') as file:
        return file.read().strip()


def source(root, place):
    """The text at `place` in the tree `root`."""
    path, _, lines = place.rpartition(':')
    first, last = map(int, lines.split('-'))
    with open(os.path.join(root, path), encoding='utf-8') as file:
        return ''.join(file.readlines()[first - 1:last])


def rewritten(base, head, root, old):
    """The definitions with a digest of their body in the dump `head` and none in `base`, of the same printed type, and
    those of them whose source in the tree `root` is not that of the same name in the base (`old`)."""
    names = [n for n in head if n in base and head[n].body and not base[n].digest and head[n].type == base[n].type]
    return names, [n for n in names if not head[n].place or not old.has(n, normal(source(root, head[n].place)))]


# ---- The comparison

# The kinds of a declaration that is part of an inductive type, and says more than its type does.
PARTS = {'inductive', 'constructor', 'projection'}


def differs(old, new):
    """The rows `old` and `new` of one declaration state different things."""
    if new.kind != old.kind and (new.kind in ('axiom', 'opaque') or PARTS & {old.kind, new.kind}):
        return True
    if old.digest and new.digest:
        return (old.digest, old.body) != (new.digest, new.body)
    return old.type != new.type


def grown(base, head):
    """The constructors that the dump `head` has and the dump `base` has not, by their type, for the types of `base`."""
    out = {}
    for n, row in head.items():
        if row.kind == 'constructor' and (n not in base or base[n].kind != 'constructor') and split(n)[0] in base:
            out.setdefault(split(n)[0], []).append(n)
    return out


def compare(base, head, accepted, bodies=()):
    """The declarations of the dump `base` that the dump `head` deletes and those that it restates (another type or
    body, a new constructor, or an axiom or opaque constant in place of something else; `bodies` are definitions with
    another body that the dumps do not show), those of them that Lean generated for an accepted type, and the unaccepted
    ones, under the exceptions `accepted`. The printed types do not tell that a declaration is as before, so one that
    has a reason and no digest in one of the dumps counts as restated."""
    accepted = {n: r for n, r in accepted.items() if (n in head) != bool(DELETED.match(r))}
    gone = sorted(n for n in base if n not in head)
    changed = {n for n in base if n in head and (differs(base[n], head[n]) or
                                                 n in accepted and not (base[n].digest and head[n].digest))}
    changed = sorted(changed | set(bodies) | set(grown(base, head)))

    def owner(types, n):
        while (n := split(n)[0]) and n not in types:
            pass
        return n

    def generated(dump, names):
        """The declarations of `names` that Lean generated for an accepted inductive type of `names`, read from
        `dump`. A kept constructor or field is one of them only when the type itself has another statement: the reason
        for a new constructor says nothing about an old one."""
        types = {n for n in names if n in accepted and dump[n].kind == 'inductive'}
        return {n for n in names if n not in accepted and (t := owner(types, n)) and made(dump, t, n)
                and (t not in head or dump[n].kind not in PARTS or differs(base[t], head[t]))}

    inner = generated(base, gone) | generated(head, changed)
    return gone, changed, inner, [n for n in gone + changed if n not in accepted and n not in inner]


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('base')
    ap.add_argument('head')
    ap.add_argument('--base-commit', help='the commit of the base, for a base without digests')
    ap.add_argument('--root', default=os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
                    help='the tree of the head (default: that of this script)')
    ap.add_argument('--exceptions', action='append')
    ap.add_argument('--allow-kept', action='store_true')
    ap.add_argument('--approve', action='store_true')
    a = ap.parse_args()
    paths = a.exceptions or [os.path.join(os.path.dirname(os.path.abspath(__file__)), 'statements-exceptions.txt')]
    base, head, accepted = load(a.base), load(a.head), exceptions(paths)
    if a.base_commit and toolchain(a.root, a.base_commit) != toolchain(a.root):
        base = {n: Row(row.kind, row.type) for n, row in base.items()}
    old, by_source, bodies = None, [], []
    if any(head[n].body and not base[n].digest for n in head if n in base):
        if not a.base_commit:
            sys.exit(f'{a.base} has no digests: its definitions are compared by their source at --base-commit')
        old = Sources(a.root, a.base_commit)
        by_source, bodies = rewritten(base, head, a.root, old)
    gone, changed, inner, bad = compare(base, head, accepted, bodies)
    listed = os.path.join(os.path.dirname(paths[0]), 'statements-approved.txt')
    approved = approvals(listed)
    now = digests(head, [n for n in changed if n in accepted and n not in bad])
    other = sorted(n for n, digest in now.items() if approved.get(n) != digest)
    added = sum(n not in base for n in head)
    print(f'base {len(base)} declarations, head {len(head)}: {len(gone)} gone, {len(changed)} restated, {added} added')
    printed = sum(n in base and not (base[n].digest and head[n].digest) for n in head)
    if printed:
        print(f'  {printed} declarations were compared by the printed type, since a dump has no digest of it or the '
              'base has another toolchain: a change of their universes, of implicit arguments or of arguments with '
              'their default value alone is not seen, so a reader has to look for one in the source (git diff '
              f"{a.base_commit or 'BASE'} HEAD -- '*.lean') and to write a line for it")
    if old:
        print(f'  {len(by_source)} definitions with values in Prop were compared by their source at {a.base_commit}, '
              f'{len(bodies)} of them differ')

    def body(n):
        """The source of a definition with values in Prop, before and now, for a reader."""
        if not head[n].body:
            return ''
        now = source(a.root, head[n].place).rstrip('\n') if head[n].place else ''
        before = old.find(n) if old else []
        return ''.join(f'\n    source at {path} before:\n{text}' for path, text in before) + \
            f'\n    source at {head[n].place} now:\n{now}'

    new, parts, hidden = grown(base, head), {}, '\n    the printed type hides the difference'
    for n in sorted(inner & set(changed)):
        if head[n].kind in PARTS:
            parts.setdefault(split(n)[0], []).append(n)
    alike = [n for n in changed if n not in new and n not in bodies and not differs(base[n], head[n])]
    if alike:
        print(f'  {len(alike)} of the restated ones print as before, and only their lines say that they changed')

    def types(n, whole=False):
        """The type of `n` before and now for a reader: from a little before the first difference, or the whole."""
        before, after = base[n].type, head[n].type
        if whole:
            return before, after
        i = next((i for i, (x, y) in enumerate(zip(before, after)) if x != y), min(len(before), len(after)))
        start = max(0, i - 100)
        return [('...' if start else '') + t[start:i + 200] + ('...' if len(t) > i + 200 else '')
                for t in (before, after)]

    def constructors(n, whole=False):
        """The new constructors of an inductive type, and the changed constructors and fields that its reason accepts,
        for a reader."""
        out = ''.join(f'\n    new constructor {c} : {head[c].type}' for c in new.get(n, ()))
        for c in parts.get(n, ()):
            before, after = types(c, whole)
            out += f'\n    changed {base[c].kind} {c} : {before}\n      now {head[c].kind} : {after}'
            out += '\n  ' + hidden.lstrip('\n') if base[c].type == head[c].type else ''
        return out

    def cause(n):
        """What changed: a word for the output."""
        if n in new and not differs(base[n], head[n]):
            return 'new constructors of'
        same = base[n].kind == head[n].kind and base[n].digest and base[n].digest == head[n].digest
        return 'changed body of' if n in bodies or same else 'changed'

    for n in sorted((set(gone + changed) & set(accepted)) - set(bad) - set(other)):
        print(f'  accepted {n}: {accepted[n]}{constructors(n)}')
    if inner:
        print(f'  accepted {len(inner)} declarations that Lean generated for deleted or changed types')
    if a.approve:
        for n in other:
            print(f'  approved {head[n].kind} {n} : {head[n].type}\n    before {base[n].kind} : {base[n].type}\n'
                  f'    reason: {accepted[n]}{constructors(n, True)}{body(n)}{hidden if n in alike else ""}')
        with open(listed, 'w', encoding='utf-8') as out:
            out.write('# The statement that each reason for a changed statement accepts (scripts/statements.py '
                      '--approve)\n')
            out.writelines(f'{n} {now[n]}\n' for n in sorted(now))
        other = []
    for n in other:
        print(f'  not approved {head[n].kind} {n} : {head[n].type[:300]}\n    '
              + ('its statement changed after the reason was accepted: ' if n in approved else
                 'nobody has approved this statement for its reason: ') + accepted[n] + constructors(n))
    bad += other
    for n in bad:
        if n in other:
            continue
        if n in gone:
            print(f'  gone {base[n].kind} {n} : {base[n].type[:300]}')
            if n in accepted:
                print(f'    the reason for it does not start with "deleted": {accepted[n]}')
            continue
        if base[n].type == head[n].type and base[n].kind == head[n].kind:
            print(f'  {cause(n)} {head[n].kind} {n} : {head[n].type[:300]}{constructors(n) + body(n) or hidden}')
        else:
            before, after = types(n)
            print(f'  {cause(n)} {base[n].kind} {n} : {before}\n    now {head[n].kind} : {after}{constructors(n)}')
        if n in accepted:
            print(f'    the reason for it is that of a deletion: {accepted[n]}')
    stale = sorted(set(accepted) - set(gone) - set(changed))
    for n in stale:
        print(f'  exception for a declaration that is kept: {n}')
    print(f'unaccepted: {len(bad)}')
    sys.exit(1 if bad or (stale and not a.allow_kept) else 0)


if __name__ == '__main__':
    main()
