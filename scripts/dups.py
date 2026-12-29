#!/usr/bin/env python3
"""Find duplicate statements, unused declarations and equivalent definitions in the Lean libraries.

    python3 scripts/dups.py [TREE] [--lib DIR ...] [--json OUT] [--list N]

Reads the Lean sources of TREE (default: the repository of this script) as text. Standard library only, no Lean.
By default the scan includes CertiLean and, when present, CertiLeanExamples.
Repeat --lib to select directories. The unused declaration check looks for uses in both libraries.

- DUPTHM, DUPDEF: theorems, and definitions (signature and body), with the same statement once comments and
  whitespace are dropped, bound variables are renamed by position, and every other identifier is resolved to the
  full name it denotes (namespace stack, `open`, `private` names per file, projections). The `variable` binders a
  statement uses are part of it. A second pass replaces each duplicate definition by one representative and
  regroups to a fixpoint, so two statements over two copies of one definition count too.
- near-duplicate definitions: definitions of 10 or more lines that share 70% of their 5-token shingles (MinHash, as
  near_dups.py does for theorems), with the lines beyond one definition per cluster.
- unused: public declarations whose last name component occurs in code (comments stripped) only at declaration
  sites, across the library, CertiLeanCertify, tests, audits, packages and the lakefile. A name listed
  in the axiom inventory alone has no consumer. Instances and
  declarations tagged with an attribute that registers them (simp, csimp, macro, ...) are not counted.
- equivalences: theorems `A ... <-> B ...` whose two sides are headed by two different Prop-valued definitions of
  the library, and equalities `f xs = g xs` between two different library functions over the same arguments.

The resolution follows Lean's: a name is looked up in every enclosing namespace, then at the root, in the open
namespaces and among the private names of the file, and a name that resolves nowhere loses its last component as a
projection. Names declared by commands other than the declaration keywords are not known to it, so it can miss a
duplicate but does not merge two statements whose identifiers resolve to different library declarations."""
from pathlib import Path
import argparse, collections, hashlib, json, os, random, re, subprocess, sys

OPEN, CLOSE = '([{⟨⦃', ')]}⟩⦄'
DECL = re.compile(r"^(?P<ind>[ \t]*)(?P<attrs>(?:@\[[^\]]*\]\s*)*)"
                  r"(?P<mods>(?:(?:private|protected|noncomputable|nonrec|partial|unsafe|public)\s+)*)"
                  r"(?P<kind>theorem|lemma|def|abbrev|structure|inductive|class|opaque)\s+(?P<name>[^\s:({\[⦃]+)",
                  re.M)
SCOPE = re.compile(r"^(?:(?:public|private|noncomputable|@\[expose\])\s+)*"
                   r"(namespace|section|end|mutual|open|variable|include|omit|attribute)\b([^\n]*)", re.M)
IDENT = re.compile(r"(?<![\w.'!?$«`])@?(?:_root_\.)?(?![λΠΣ])[^\W\d][\w'!?]*"
                   r"(?:\.(?![λΠΣ])[^\W\d][\w'!?]*)*")
WORD = re.compile(r"(?![λΠΣ])[^\W\d][\w'!?]*")
BOUND = re.compile(r"_b\d+$")
KEYWORDS = set("""fun let have show from by at if then else match with do return in for unless mut Type Sort Prop
forall exists where extends deriving calc suffices obtain termination_by decreasing_by structure inductive class
theorem def lemma abbrev instance open namespace end section variable private protected noncomputable partial
unsafe mutual this rfl""".split())
DEF_KINDS = ('def', 'abbrev', 'opaque', 'structure', 'inductive', 'class')
TYPES = ('structure', 'inductive', 'class')
REGISTER = ('simp', 'header_row', 'contract_row', 'csimp', 'header_simp', 'command_elab', 'tactic', 'term_elab',
            'clight_step', 'cpass', 'contract_family', 'header_total', 'extern', 'export', 'implemented_by', 'macro',
            'init', 'builtin_init', 'lower_monad_simps', 'lower_step_simps', 'instance', 'default_instance',
            'test_driver', 'match_pattern', 'reducible', 'coe', 'ext', 'grind', 'aesop', 'induction_eliminator',
            'cases_eliminator', 'certilean_assumption', 'app_unexpander', 'delab', 'env_linter', 'code_action')
SEARCH = ('CertiLean', 'CertiLeanExamples', 'CertiLeanCertify', 'tests', 'audit', 'packages',
          'lakefile.lean', 'CertiLean.lean', 'CertiLeanExamples.lean')


def strip(t):
    """Blank out comments, keeping offsets, newlines and string literals."""
    out, i, n = [], 0, len(t)
    while i < n:
        if t.startswith('/-', i):
            d, j = 1, i + 2
            while j < n and d:
                if t.startswith('/-', j): d += 1; j += 2
                elif t.startswith('-/', j): d -= 1; j += 2
                else: j += 1
            out.append(re.sub(r'[^\n]', ' ', t[i:j])); i = j
        elif t.startswith('--', i):
            j = t.find('\n', i)
            j = n if j < 0 else j
            out.append(' ' * (j - i)); i = j
        elif t[i] == '"' and not (i and t[i - 1] == "'" and t.startswith("'", i + 1)):
            j = i + 1
            while j < n and t[j] != '"':
                j += 2 if t[j] == '\\' else 1
            out.append(t[i:j + 1]); i = j + 1
        else:
            out.append(t[i]); i += 1
    return ''.join(out)


def word_at(s, k, w):
    n = len(s)
    return s.startswith(w, k) and not (k and (s[k - 1].isalnum() or s[k - 1] in "_.'")) \
        and not (k + len(w) < n and (s[k + len(w)].isalnum() or s[k + len(w)] in "_'"))


def statement(s, i):
    """The signature: text from i to the first `:=`, `where` or `|` outside brackets and `let`/`have`."""
    depth, j, n, lets = 0, i, len(s), 0
    while j < n:
        c = s[j]
        if c in OPEN: depth += 1
        elif c in CLOSE: depth = max(0, depth - 1)
        elif depth == 0:
            if word_at(s, j, 'let') or word_at(s, j, 'have'): lets += 1
            elif s.startswith(':=', j) and lets: lets -= 1; j += 2; continue
            elif s.startswith(':=', j) or c == '|': return s[i:j], j
            if word_at(s, j, 'where'): return s[i:j], j
        j += 1
    return s[i:], n


def split_top(s, sep):
    """Split s at the occurrences of sep outside brackets."""
    parts, depth, last, j = [], 0, 0, 0
    while j < len(s):
        c = s[j]
        if c in OPEN: depth += 1
        elif c in CLOSE: depth = max(0, depth - 1)
        elif depth == 0 and s.startswith(sep, j) and not (sep == ':' and s.startswith(':=', j)) \
                and not (sep == '=' and (s.startswith('==', j) or s[j - 1:j] in (':', '=', '!', '<', '>'))):
            parts.append(s[last:j]); last = j + len(sep); j += len(sep); continue
        j += 1
    parts.append(s[last:])
    return parts


def groups(head):
    """The bracketed binder groups at depth 0 of `head`, as (text, names)."""
    out, depth, start = [], 0, None
    for j, c in enumerate(head):
        if c in OPEN:
            if depth == 0: start = j
            depth += 1
        elif c in CLOSE:
            depth = max(0, depth - 1)
            if depth == 0 and start is not None:
                grp = head[start + 1:j]
                names = WORD.findall(split_top(grp, ':')[0]) if ':' in grp and ':=' not in grp else []
                if head[start] == '(' and ':' not in grp: names = WORD.findall(grp)
                out.append((head[start:j + 1], names)); start = None
    return out


def seg_binders(seg):
    """Binder names in a quantifier segment like `x y : T` or `(x : T) {y} [h : C]`."""
    out, depth, j, start, top = [], 0, 0, None, []
    while j < len(seg):
        c = seg[j]
        if c in OPEN:
            if depth == 0: start = j + 1
            depth += 1
        elif c in CLOSE:
            depth = max(0, depth - 1)
            if depth == 0 and start is not None:
                out += WORD.findall(split_top(seg[start:j], ':')[0]); start = None
        elif depth == 0:
            top.append(c)
        j += 1
    out += WORD.findall(re.split(r'[∈∉<>≤≥≠⊆⊂]', split_top(''.join(top), ':')[0])[0])
    return out


def binder_names(text, head):
    """Names bound in the statement: binder groups before the type colon, and binders of ∀, ∃, fun, λ."""
    names = [x for _, ns in groups(split_top(head, ':')[0]) for x in ns]
    for m in re.finditer(r"(?:∀|∃!?|(?<![\w.'])fun\b|λ|⨆|⨅|∑|∏)", text):
        k, depth, seg_end = m.end(), 0, None
        for j in range(k, len(text)):
            c = text[j]
            if c in OPEN: depth += 1
            elif c in CLOSE:
                if depth == 0: break
                depth -= 1
            elif depth == 0 and (c == ',' or text.startswith('=>', j) or c == '↦'):
                seg_end = j; break
        if seg_end is not None:
            names += seg_binders(text[k:seg_end])
    for m in re.finditer(r"(?<![\w.'])(?:let|have|obtain)\s+([^\W\d][\w'!?]*)", text):
        names.append(m.group(1))
    seen, out = set(), []
    for x in names:
        if x not in seen and x not in ('_', 'Type', 'Sort', 'Prop'):
            seen.add(x); out.append(x)
    return out


def rename(text, head):
    names = binder_names(text, head)
    mp = {x: f'_b{i}' for i, x in enumerate(names)}
    if not mp:
        return text
    pat = re.compile(r"(?<![\w.'!?])(" + "|".join(re.escape(x) for x in sorted(mp, key=len, reverse=True)) +
                     r")(?![\w'!?])")
    return pat.sub(lambda m: mp[m.group(1)], text)


class Scope:
    def __init__(self, kind, name=''):
        self.kind, self.name, self.opens, self.vars, self.incl = kind, name, [], [], set()


def command(s, start):
    """The text of the command at `start`, through its indented continuation lines."""
    end = s.find('\n', start)
    while end >= 0 and end + 1 < len(s) and s[end + 1] in ' \t\n':
        end = s.find('\n', end + 1)
    return s[start:end if end >= 0 else len(s)]


def parse_var_groups(text):
    """Binder groups of a `variable` command: (text, names, mentioned identifiers)."""
    out = []
    for g, names in groups(text):
        inner = g[1:-1]
        typ = split_top(inner, ':')[-1] if ':' in inner else (inner if g[0] == '[' else '')
        out.append((re.sub(r'\s+', ' ', g), names, set(WORD.findall(typ))))
    return out


def files_of(tree, libs):
    out = []
    for lib in libs:
        for d, sub, fs in os.walk(os.path.join(tree, lib)):
            sub[:] = sorted(x for x in sub if x != '.lake')
            out += [os.path.join(d, f) for f in sorted(fs) if f.endswith('.lean')]
    return out


def scan(tree, libs):
    """Declarations of the library with their scope: namespace, opens, variables, attributes."""
    decls, attributes = [], collections.defaultdict(set)
    for p in files_of(tree, libs):
        raw = Path(p).read_text(encoding='utf-8')
        s = strip(raw)
        rel = os.path.relpath(p, tree)
        events = [(m.start(), 'scope', m) for m in SCOPE.finditer(s)] + [(m.start(), 'decl', m) for m in DECL.finditer(s)]
        events.sort(key=lambda e: e[0])
        stack, once = [Scope('file')], None
        for pos, what, m in events:
            if what == 'scope':
                cmd, arg = m.group(1), m.group(2).strip()
                if cmd == 'namespace':
                    stack.append(Scope('ns', arg.split()[0] if arg else ''))
                elif cmd == 'section':
                    stack.append(Scope('sec', arg))
                elif cmd == 'mutual':
                    stack.append(Scope('mutual'))
                elif cmd == 'end':
                    if len(stack) > 1: stack.pop()
                elif cmd == 'open':
                    arg = re.sub(r'\s+', ' ', command(s, m.start(2))).strip()
                    single = arg.endswith(' in')
                    body = re.sub(r'\([^)]*\)|\b(?:hiding|renaming)\b.*$', ' ', arg[:-3] if single else arg)
                    names = [x for x in body.split() if x not in ('scoped', 'in')]
                    if single: once = ('open', names)
                    else: stack[-1].opens += names
                elif cmd == 'variable':
                    stack[-1].vars += parse_var_groups(command(s, m.start(2)))
                elif cmd in ('include', 'omit'):
                    names = set(WORD.findall(arg.replace(' in', ' ') if arg.endswith(' in') else arg)) - {'in'}
                    if arg.endswith(' in'): once = (cmd, names)
                    elif cmd == 'include': stack[-1].incl |= names
                    else:
                        for sc in stack: sc.incl -= names
                elif cmd == 'attribute':
                    am = re.match(r'\[([^\]]*)\]\s*(.*)', arg)
                    if am:
                        for nm in am.group(2).split(): attributes[nm.split('.')[-1]].add(am.group(1))
                continue
            name = m.group('name')
            if name.startswith('$') or (m.group('ind') and not any(sc.kind == 'mutual' for sc in stack)):
                continue
            kind, mods = m.group('kind'), m.group('mods').split()
            sig, end = statement(s, m.end())
            body = ''
            if kind not in ('theorem', 'lemma'):
                nxt = DECL.search(s, end)
                stop = nxt.start() if nxt else len(s)
                body = s[end:stop].split('\n\n')[0] if kind in ('def', 'abbrev', 'opaque') else s[end:stop]
                body = re.split(r'\n(?:namespace|end|section|open|variable|attribute|instance|@\[|#|set_option|mutual)\b',
                                body)[0]
            ns = '.'.join(sc.name for sc in stack if sc.kind == 'ns' and sc.name)
            full = name[len('_root_.'):] if name.startswith('_root_.') else (ns + '.' + name if ns else name)
            scope = full.rpartition('.')[0]
            opens = [o for sc in stack for o in sc.opens]
            incl = set().union(*(sc.incl for sc in stack))
            if once and once[0] == 'open': opens = opens + once[1]
            elif once and once[0] == 'include': incl = incl | once[1]
            elif once and once[0] == 'omit': incl = incl - once[1]
            once = None
            line = s.count('\n', 0, m.start('kind')) + 1
            nlines = s.count('\n', m.start(), end if kind in ('theorem', 'lemma') else end + len(body)) + 1
            decls.append(dict(kind=kind, name=name, full=full, ns=ns, scope=scope, file=rel, line=line, lines=nlines,
                              private='private' in mods, protected='protected' in mods,
                              attrs=re.findall(r'@\[([^\]]*)\]', m.group('attrs')), sig=sig, body=body,
                              opens=opens, vars=[g for sc in stack for g in sc.vars], incl=sorted(incl)))
    for d in decls:
        d['attrs'] += sorted(attributes.get(d['name'].split('.')[-1], ()))
    return decls


class Resolver:
    """Resolves identifiers to the full names of library declarations, as Lean does."""

    def __init__(self, decls):
        self.public, self.private = {}, collections.defaultdict(dict)
        self.namespaces = set()
        for d in decls:
            key = ('private ' + d['file'] + ' ' + d['full']) if d['private'] else d['full']
            names = [d['full']]
            if d['kind'] == 'inductive':
                names += [d['full'] + '.' + c for c in re.findall(r'(?m)^\s*\|\s*([^\W\d][\w\'!?]*)', d['body'])]
            elif d['kind'] in ('structure', 'class'):
                ctor = re.search(r'(?m)^\s+([^\W\d][\w\'!?]*)\s*::', d['body'])
                names.append(d['full'] + '.' + (ctor.group(1) if ctor else 'mk'))
                for fm in re.finditer(r'(?m)^\s+((?:[^\W\d][\w\'!?]*\s+)*[^\W\d][\w\'!?]*)\s*:(?!=)', d['body']):
                    names += [d['full'] + '.' + f for f in fm.group(1).split()]
            for i, n in enumerate(names):
                k = key if i == 0 else (key + n[len(d['full']):])
                (self.private[d['file']] if d['private'] else self.public).setdefault(n, k)
            parts = d['full'].split('.')
            for i in range(1, len(parts)):
                self.namespaces.add('.'.join(parts[:i]))
            if d['ns']: self.namespaces.add(d['ns'])
        self.decl = {}
        for d in decls:
            self.decl[('private ' + d['file'] + ' ' + d['full']) if d['private'] else d['full']] = d

    def prop(self, key):
        """Whether the library declaration `key` is a Prop-valued definition or a Prop structure."""
        d = self.decl.get(key)
        if not d or d['kind'] not in DEF_KINDS: return False
        return re.sub(r'\s+', ' ', split_top(d['sig'], ':')[-1]).strip().endswith('Prop')

    def find(self, name, file):
        return self.private[file].get(name) or self.public.get(name)

    def opens(self, d):
        """The namespaces opened at d: each `open A` opens every A under an enclosing namespace or the root."""
        key = (d['ns'], tuple(d['opens']))
        if getattr(self, '_ok', None) == key: return self._oc
        lib, ext = [], []
        for o in d['opens']:
            hits = [p + '.' + o for p in prefixes(d['ns']) if p + '.' + o in self.namespaces]
            if o in self.namespaces: hits.append(o)
            if hits: lib += hits
            else: ext.append(o)
        self._ok, self._oc = key, (lib, tuple(sorted(set(ext))))
        return self._oc

    def resolve(self, tok, d):
        """The library declaration `tok` denotes at d (with any projections), or ('ext', tok, external opens)."""
        file, ns = d['file'], d['scope']
        if tok.startswith('_root_.'):
            r = self.find(tok[7:], file)
            return r if r else 'ext ' + tok[7:]
        lib, ext = self.opens(d)
        parts = tok.split('.')
        for k in range(len(parts), 0, -1):
            name, proj = '.'.join(parts[:k]), ''.join('.' + x for x in parts[k:])
            hits = {self.find(p + '.' + name, file) for p in prefixes(ns)} - {None}
            if not hits:
                hits = {self.find(name, file)} | {self.find(o + '.' + name, file) for o in lib}
                hits -= {None}
            if hits:
                return '|'.join(sorted(hits)) + proj
        return 'ext ' + tok + ('' if not ext else ' [' + ' '.join(ext) + ']')


def prefixes(ns):
    """The enclosing namespaces of ns, innermost first, without the root."""
    parts = ns.split('.') if ns else []
    return ['.'.join(parts[:i]) for i in range(len(parts), 0, -1)]


def used_vars(d, text):
    """The `variable` groups a statement uses: named groups it mentions (or `include`s), closed under their types,
    and instance groups over those names."""
    mentioned = set(WORD.findall(text)) | set(d['incl'])
    vs = d['vars']
    inc, changed = set(), True
    while changed:
        changed = False
        for i, (g, names, typ) in enumerate(vs):
            if i in inc: continue
            if (names and mentioned & set(names)) or \
                    (not names and g.startswith('[') and typ & mentioned and
                     all(x in mentioned for x in typ if any(x in n for _, n, _ in vs))):
                inc.add(i); mentioned |= typ | set(names); changed = True
    return [vs[i][0] for i in sorted(inc)]


def tokens(d, R):
    """The statement of d as literal text and resolved identifiers: [(is_ident, value)]."""
    sig = re.sub(r'\s+', ' ', d['sig']).strip()
    thm = d['kind'] in ('theorem', 'lemma')
    text = sig if thm else sig + ' := ' + re.sub(r'\s+', ' ', d['body']).strip()
    vs = used_vars(d, text)
    pre = ' '.join(vs)
    head = (pre + ' ' + sig).strip()
    text = rename((pre + ' ⊢ ' + text) if pre else text, head)
    self_key = ('private ' + d['file'] + ' ' + d['full']) if d['private'] else d['full']
    out, last = [], 0
    for m in IDENT.finditer(text):
        tok = m.group(0)
        at = tok.startswith('@')
        core = tok[1:] if at else tok
        if core in KEYWORDS or BOUND.match(core.split('.')[0]):
            continue
        out.append((False, text[last:m.start()] + ('@' if at else '')))
        r = R.resolve(core, d)
        out.append((True, '_self' if r == self_key else r))
        last = m.end()
    out.append((False, text[last:]))
    return out


def key_of(toks, canon):
    return ''.join(canon.get(v, v) if ident else v for ident, v in toks)


def duplicates(decls, R):
    """DUPTHM and DUPDEF groups, without and with the substitution of duplicate definitions."""
    for d in decls:
        d['toks'] = tokens(d, R)
        d['key'] = ('private ' + d['file'] + ' ' + d['full']) if d['private'] else d['full']

    def group(canon):
        thm, dfn = collections.defaultdict(list), collections.defaultdict(list)
        for d in decls:
            k = key_of(d['toks'], canon)
            if d['kind'] in ('theorem', 'lemma'):
                if len(k) > 20: thm[k].append(d)
            elif len(k) > 30:
                dfn[(d['kind'] in TYPES, k)].append(d)
        return [g for g in thm.values() if len(g) > 1], [g for g in dfn.values() if len(g) > 1]

    first = group({})
    canon = {}
    while True:
        tg, dg = group(canon)
        new = dict(canon)
        for g in dg:
            rep = min(g, key=lambda x: (len(x['full']), x['file'], x['line']))
            for x in g:
                if x is not rep: new[x['key']] = canon.get(rep['key'], rep['key'])
        if new == canon:
            return first, (tg, dg), canon
        canon = new


def near_defs(decls, minl=10):
    """MinHash clusters of definitions of minl+ lines sharing 70% of their 5-token shingles."""
    big = [d for d in decls if d['kind'] in ('def', 'abbrev') and d['lines'] >= minl]
    random.seed(1)
    salts = [random.getrandbits(32) for _ in range(48)]
    shingles, sigs = [], []
    for d in big:
        toks = re.findall(r"[A-Za-z_][A-Za-z0-9_.']*|\S", d['sig'] + ' := ' + d['body'])
        sh = {" ".join(toks[i:i + 5]) for i in range(max(1, len(toks) - 4))}
        hs = [int(hashlib.blake2b(x.encode(), digest_size=8).hexdigest(), 16) for x in sh]
        shingles.append(sh)
        sigs.append([min(h ^ s for h in hs) for s in salts])
    buckets = collections.defaultdict(list)
    for i, sg in enumerate(sigs):
        for b in range(12):
            buckets[(b, tuple(sg[b * 4:(b + 1) * 4]))].append(i)
    parent = list(range(len(big)))

    def find(a):
        while parent[a] != a:
            parent[a] = parent[parent[a]]; a = parent[a]
        return a
    for v in buckets.values():
        if 1 < len(v) < 60:
            for x in range(len(v)):
                for y in range(x + 1, len(v)):
                    a, b = v[x], v[y]
                    if len(shingles[a] & shingles[b]) / max(1, len(shingles[a] | shingles[b])) >= 0.7:
                        parent[find(a)] = find(b)
    cl = collections.defaultdict(list)
    for i in range(len(big)):
        cl[find(i)].append(big[i])
    return sorted((c for c in cl.values() if len(c) > 1), key=lambda c: -sum(x['lines'] for x in c))


def code_files(tree):
    try:
        fs = subprocess.run(['git', '-C', tree, 'ls-files', '--'] + list(SEARCH), capture_output=True, text=True,
                            check=True).stdout.split()
    except (OSError, subprocess.CalledProcessError):
        fs = [os.path.relpath(p, tree) for p in files_of(tree, [x for x in SEARCH if not x.endswith('.lean')])]
        fs += [x for x in SEARCH if x.endswith('.lean')]
    return [f for f in fs if f.endswith(('.lean', '.py', '.sh', '.toml'))]


def unused(tree, decls):
    """Public declarations whose last name component occurs in code only at declaration sites."""
    count = collections.Counter()
    for f in code_files(tree):
        # Axioms.lean checks that listed targets exist and have the permitted dependencies.
        # Listing a name there does not exercise it. Other audits contain real proofs.
        if f == 'audit/Axioms.lean':
            continue
        try:
            text = Path(tree, f).read_text(encoding='utf-8')
        except OSError:
            continue
        if f.endswith('.lean'): text = strip(text)
        for m in re.finditer(r"«[^»]*»|[^\W\d][\w'!?]*", text):
            count[m.group(0).strip('«»')] += 1
    sites = collections.Counter(d['name'].split('.')[-1] for d in decls)
    out = []
    for d in decls:
        if d['private']: continue
        attrs = ' '.join(d['attrs'])
        if any(re.search(r'(^|[\s,])' + re.escape(a) + r'\b', attrs) for a in REGISTER): continue
        last = d['name'].split('.')[-1]
        if count[last] <= sites[last]:
            out.append(d)
    return out


def conclusion(sig):
    parts = split_top(re.sub(r'\s+', ' ', sig), ':')
    if len(parts) < 2: return None
    c = ':'.join(parts[1:]).strip()
    while re.match(r'^∀', c):
        cut = split_top(c, ',')
        if len(cut) < 2: return c
        c = ','.join(cut[1:]).strip()
    return c


def head(side, d, R):
    s = side.strip()
    while s.startswith('(') and s.endswith(')') and len(split_top(s, ' ')) == 1 and split_top(s[1:-1], ')') == [s[1:-1]]:
        s = s[1:-1].strip()
    if s.startswith('¬'): s = s[1:].strip()
    m = IDENT.match(s)
    if not m: return None, s
    tok = m.group(0).lstrip('@')
    if tok in KEYWORDS: return None, s
    r = R.resolve(tok, d)
    return (r if not r.startswith('ext ') and '|' not in r and r in R.decl and R.decl[r]['kind'] in DEF_KINDS
            else None), s


def equivalences(decls, R, canon):
    """Prop <-> Prop theorems between two library definitions, and equalities between two library functions."""
    props, funs = [], []
    for d in decls:
        if d['kind'] not in ('theorem', 'lemma'): continue
        c = conclusion(d['sig'])
        if not c: continue
        iff = split_top(c, '↔')
        if len(iff) == 2:
            (hl, L), (hr, Rt) = head(iff[0], d, R), head(iff[1], d, R)
            boolish = any(re.search(r'=\s*(true|false)\s*$', x.strip()) for x in iff)
            if hl and hr and canon.get(hl, hl) != canon.get(hr, hr) and not boolish and R.prop(hl) and R.prop(hr):
                props.append(dict(name=d['full'], file=d['file'], line=d['line'], left=hl, right=hr))
            continue
        if len(split_top(c, '→')) > 1: continue
        eq = split_top(c, '=')
        if len(eq) != 2: continue
        (hl, L), (hr, Rt) = head(eq[0], d, R), head(eq[1], d, R)
        if not hl or not hr or canon.get(hl, hl) == canon.get(hr, hr): continue
        al, ar = split_top(L.strip(), ' ')[1:], split_top(Rt.strip(), ' ')[1:]
        if sorted(al) == sorted(ar):
            funs.append(dict(name=d['full'], file=d['file'], line=d['line'], left=hl, right=hr))
    return props, funs


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('tree', nargs='?', default=os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
    ap.add_argument('--lib', action='append')
    ap.add_argument('--json')
    ap.add_argument('--list', type=int, default=0)
    a = ap.parse_args()
    libs = a.lib or ['CertiLean']
    if not a.lib and os.path.isdir(os.path.join(a.tree, 'CertiLeanExamples')):
        libs.append('CertiLeanExamples')
    decls = scan(a.tree, libs)
    R = Resolver(decls)
    (tg1, dg1), (tg, dg), canon = duplicates(decls, R)
    nd = near_defs(decls)
    un = unused(a.tree, decls)
    props, funs = equivalences(decls, R, canon)
    nthm = sum(d['kind'] in ('theorem', 'lemma') for d in decls)

    def size(gs): return f"{len(gs)} groups, {sum(len(g) for g in gs)} members"
    print('libraries:', ' '.join(libs))
    print(f'declarations {len(decls)}: theorems {nthm}, definitions {len(decls) - nthm}')
    print(f'DUPTHM {size(tg)} ({size(tg1)} before substituting duplicate definitions)')
    print(f'DUPDEF {size(dg)} ({size(dg1)} before substituting duplicate definitions)')
    print(f"near-duplicate definitions {len(nd)} clusters, {sum(len(c) for c in nd)} definitions, "
          f"{sum(sum(x['lines'] for x in c) - max(x['lines'] for x in c) for c in nd)} lines beyond one per cluster")
    print(f'unused {len(un)}', dict(collections.Counter(d["kind"] for d in un)))
    print(f'equivalences Prop<->Prop {len(props)} theorems, '
          f'{len({tuple(sorted((r["left"], r["right"]))) for r in props})} definition pairs; '
          f'function equalities {len(funs)}')

    def show(title, gs):
        for g in gs[:a.list]:
            print(f'  {title}: ' + ', '.join(f"{x['full']} ({x['file']}:{x['line']})" for x in g))
    if a.list:
        show('DUPTHM', tg); show('DUPDEF', dg)
        for c in nd[:a.list]:
            print(f"  near {len(c)} definitions, {sum(x['lines'] for x in c)} lines: "
                  + ', '.join(f"{x['full']} ({x['file']}:{x['line']})" for x in c[:4]))
        for r in (props + funs)[:a.list]:
            print(f"  equivalence {r['file']}:{r['line']} {r['name']}: {r['left']} ~ {r['right']}")
    if a.json:
        brief = lambda x: {k: x[k] for k in ('full', 'kind', 'file', 'line', 'lines')}
        report = dict(thm=[[brief(x) for x in g] for g in tg], dfn=[[brief(x) for x in g] for g in dg],
                       thm_first=[[brief(x) for x in g] for g in tg1], dfn_first=[[brief(x) for x in g] for g in dg1],
                       near_defs=[[brief(x) for x in c] for c in nd], unused=[brief(x) for x in un],
                       props=props, funs=funs)
        with open(a.json, 'w', encoding='utf-8') as out:
            json.dump(report, out, indent=1)


if __name__ == '__main__':
    main()
