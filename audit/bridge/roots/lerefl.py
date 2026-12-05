#!/usr/bin/env python3
# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Authors: Robert Joseph George
"""lerefl.py EXPORT[,EXPORT...] [--check] [--out DIR] [--trusted LIST] [--lean-v LEAN.v]
       [--with NAME=FILE[:CHECKED]]... NAME=FILE:CHECKED...
   lerefl.py EXPORT[,EXPORT...] --auto ROOT[,ROOT...] [--pairs PAIRS] [--out DIR] [--trusted LIST]
       [--lean-v LEAN.v] [--with NAME=FILE[:CHECKED]]... [NAME=FILE:CHECKED...]

Write (or, with --check, compare with the files of DIR, default this directory) the checked replacement
FILE (patch 0009) of each Lean theorem or definition NAME of the lean4export (format 3.1.0)
exports, read together by
declaration name in the order the import reads them (e.g. ../box/run.sh's step.ndjson, then a row's
delta): Lean's own proof term, printed by l2r.py, rewritten so that it names no inductive that the
import declares with an import flag outside LIST (default ../compose/trusted-assumptions.txt).  The
proofs are rewritten, and no flag is added.

Which inductives carry a flag (rocq-lean-import, lean.ml): an inductive with a constructor that is in
Lean's Prop at the instance used (bit j of an instance is set when universe j is 0) and that Lean
eliminates into every sort (its recursor has a motive universe), while Rocq has it in SProp: declared
with universe checking off ("relies on an unsafe universe hierarchy": Lean 4.35's Std order classes
Std.Refl .. Std.IsLinearOrder, the other Std classes of the rows), or, with one constructor without
fields, with definitional UIP (Lean's Eq, HEq and True, which LIST names, and PUnit.{0}).  An inductive
that LEAN.v (the plugin's src/Lean.v) registers as lean.<name> is not imported, so it has no flag.  A
constant reaches a flag when its type, its value or (for an inductive, constructor or recursor) the
types of its group name, at the instance used, a flagged inductive outside LIST or a constant that
reaches one; the NAMEs of the entries and of --with (other checked replacements, printed as CHECKED,
default NAME with "_" for "." and "_checked") reach none (each file is checked on its own by the gate
of run.sh).

The rewrite of the printed proof of NAME (each rule replaces a use by a term without a flagged
inductive; Rocq's kernel checks the result, so the script is not trusted):
  le_refl  `Std.le_refl._simp_1` at `Nat` and `instLENat` with its four arguments (the simp lemma
           `(a <= a) = True` through any Std.Refl instance of Nat, e.g. from Nat.instIsLinearOrder or
           Lean.Grind.instIsPreorderNat) as `eq_true (a <= a) (Nat.le.refl a)`;
  punit    `PUnit.{0}` as Lean's `True` and `PUnit.unit.{0}` as `True.intro` (`cases` on a nested
           inductive at a motive in Prop: its casesOn gives the auxiliary motives `fun _ => PUnit.{0}`);
  copy     any other definition or theorem that reaches a flag, used at universe levels without a
           parameter: a local definition `<CHECKED>_c<k>` before the replacement, Lean's own type and
           value at that instance printed by the same rules (a theorem's proof with Qed);
  reduce a closed term (no loose bound variable) that reaches a flag and that the other
           rules refuse or do not print, as its weak-head reduct: Lean's definitions unfolded at the levels
           of their use, beta, zeta and the projection of a constructor, step by step, the first reduct
           that reaches no flag (at most 4000 steps; theorems, axioms and opaque constants are not unfolded,
           so a proof stays as it is).  `==` at UInt8 .. USize in Lean 4.35 is `BEq.beq` at
           `Std.PreorderPackage.toBEq (Std.LinearPreorderPackage.toPreorderPackage
           (Std.LinearOrderPackage.toLinearPreorderPackage instLinearOrderPackageUInt16))`, whose package
           type names the Std order classes; its reduct is `instBEqOfDecidableEq UInt16 instDecidableEqUInt16`
           (through `inferInstance` and the package's `let`s), which names none;
  and      a Prop structure that reaches a flag: an inductive with one
           type, one constructor of n >= 1 fields, no index, no universe parameter, not recursive, and a
           recursor into every sort (Lean's rule for large elimination then makes every field a proof),
           none of whose field types names an earlier field, as the nested And of its field types: the
           structure as a local definition `<CHECKED>_a<k>` (`fun params => And F1 (And F2 .. Fn)`; one
           field: `fun params => F1`), its constructor as one of nested `And.intro` (one field: the field
           itself), its recursor as one of the minor premise applied to the fields, and each field (a
           `proj` node) as And's destructuring lets; the projection functions, casesOn and the theorems
           that name the structure are copies, their statements printed by the same rules.  The type of
           each local definition is Lean's type of the constant, printed by the same rules; the recursor's
           `motive (mk fields)` is convertible with `motive t` by SProp's proof irrelevance (Lean.v's And
           is an SProp record); Rocq's kernel checks the file, and the import checks the replacement's
           statement, which names no such structure (a statement that does is refused).  The nested And
           is convertible with proofs of the structure only (SProp), not with the structure, so a use in
           the body of a definition NAME, directly or through copied definitions with no theorem's proof
           between, is refused too: the import compares that body with Lean's.
A rule whose target (eq_true, LE.le, Nat.le.refl, True, True.intro, And, And.intro) the exports do not
declare before NAME is not used.

Nodes that l2r.py does not print (the PUnit row's entries reach them):
  string   a string literal as the import's term of it (lean.ml's String case): `String.ofList` of the list
           (`List.cons` and `List.nil` at Char, instance 1) of the `Char.ofNat` of each code point, each of
           these constants printed as any use (its checked replacement, its Rocq name or its copy); not
           printed when the exports do not declare them all before NAME;
  proj     field i of a structure with one constructor of n >= 2 fields (Lean's PProd and And of the
           `_f` functionals and brecOn proofs, PSigma, Prod and WellFoundedRelation of the `_unary` terms)
           as Rocq's destructuring let `(let (_, .., pj, .., _) := t in pj)`: Rocq infers the inductive and
           its instance from the type of t and elaborates the let as the primitive projection of a record
           or as a match, the plugin's two translations of a projection (lean.ml Proj), and the import's
           check (type and body convertible) compares the result with Lean's; any other projection stops
           the script;
  instance a constant of --with or of the entries used at an instance m (not 0; a universe-polymorphic
           replacement, as gen_sparse.py poly's file of each `_sparseCasesOn`) as the constant that its
           FILE in DIR registers as lean.<its import name>_inst<m>.checked (the plugin's name of that
           instance, lean.ml get_checked_def; the import name from the export's components, so the
           numeric 0 of a _private.<module>.0.<name> joins <module>0); a FILE without that Register
           stops the script (exit 1).  Anything else that reaches a flag is refused: an inductive, constructor or recursor
of such a group that the and rule does not print (the refusal names why), an axiom, opaque or quot constant, a use at a universe parameter, or the statement of
NAME itself.  A definition NAME is written as a Definition (`:=`, transparent, so that its
uses compute as Lean's), one file for each definition; the import checks its type and body convertible to
Lean's.  A refused NAME prints
  <NAME>: refused, needs unsafe-hierarchy import flags (<flags>; through <constants>)
its FILE is not written or compared, and the script exits 3 after the other entries.  The statement
of each FILE is l2r.py's print of NAME's type, so the import's check (type and body convertible)
compares it with Lean's.

One statement, one file: entries with the same FILE share one lemma, which FILE registers
once for each of their NAMEs (`Register CHECKED as lean.<NAME>.checked.`, the same CHECKED: the plugin
maps every NAME to that one constant); their statements must print the same, and the proof is that of
the first of them in the order of the arguments whose proof is not refused (the import compares the
bodies up to the irrelevance of SProp proofs, so one proof serves every theorem of the statement; a
NAME whose own proof is refused is then served, not refused).  Two FILEs with the same statement, two
statements in one FILE or two CHECKED for one FILE stop the script (exit 2) before it writes a file.

The import declares no constant for a NAME with a checked replacement (lean.ml declare_def): every
other .v file of DIR that names NAME by its import name (e.g. BitVec_extractLsb'_append_eq_left in
Assemble3EqSomeIff.v) is rewritten to name CHECKED, and --check reports a file that still names it.
The script stops with an error (exit 2) when NAME is not a theorem or definition without universe
parameters, when its proof or body reaches no flag (it needs no replacement), or at a node that neither
l2r.py nor the rules above print and no rule replaces, in each case before it writes a file; --check exits 1
when a file differs from the output.

--auto ROOTS (one construction for every theorem or definition of a closure, not a
list): the entries are, besides the NAMEs given, every theorem or definition of the exports that a ROOT
reaches through the types and values of the constants it names (ROOT included), that reaches a flag
outside LIST through its value, whose own value names such a flag directly or through a constant that is
not an entry, and whose type reaches none once the entries are replaced: NAME=<R>.v:<R>_checked with <R>
the import name of NAME (theorems of one statement share the first one's FILE).  The others that reach
a flag are not entries: one with universe parameters, one whose type reaches a flag (its statement
needs it), one that the roots reach only through the value of an entry, an axiom, opaque or quot
constant, an inductive; each is printed
  <NAME>: not an entry, <why> (<flags>)
and an entry that the rules refuse stays refused (exit 3).  PAIRS gets one line NAME=FILE:CHECKED for each
FILE written (../uint/split.py's form; the caller copies DIR's files next to the import), and the script
prints for each ROOT the flags that it still reaches with the written entries replaced:
  <ROOT>: reaches no import flag outside the list (<n> entries written)
  <ROOT>: still reaches <flags> (through <constants>)
(the reach of l2r.py's flags, as the import declares them: the prediction of the assumption check, not
the check; the import compiles and ../box/assumptions.sh checks).
Python only."""
import json, os, re, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import l2r

HERE = os.path.dirname(os.path.abspath(__file__))
REASON = 'needs unsafe-hierarchy import flags'
RULES = {
    'le_refl': "each `Std.le_refl._simp_1` at Nat ((a <= a) = True through a Std.Refl instance of Nat) as\n"
               "   `eq_true (a <= a) (Nat.le.refl : Nat.le a a)` ({n} uses)",
    'punit': "each `PUnit.{{0}}` as Lean's `True` and `PUnit.unit.{{0}}` as `True.intro` ({n} uses)",
    'copy': "each other constant that reaches such a flag as a local copy, Lean's own type and value printed\n"
            "   by the same rules ({n}: {what})",
    'reduce': "each closed term that reaches such a flag and that no other rule prints as its weak-head reduct\n"
              "   (Lean's definitions unfolded, beta, zeta, the projection of a constructor), the first that\n"
              "   reaches no flag ({n} uses)",
    'and': "each Prop structure that reaches such a flag (one constructor of proof fields, no index, no universe\n"
           "   parameter, no field type naming an earlier field) as the nested And of its field types, its\n"
           "   constructor as nested And.intro, its recursor as its minor premise applied to the fields and each\n"
           "   field as And's destructuring lets, local definitions ({n}: {what})",
}
REDUCE_STEPS = 4000
# the constants of the import's term of a string literal (l2r.py string_lit, lean.ml's String case), in the
# order of l2r.STRING_CONSTS, each with its number of universe levels and the instance of its use (List.{0}
# Char: instance 1)
STRING_USES = (('String.ofList', 0, 0), ('Char.ofNat', 0, 0), ('List.cons', 1, 1), ('List.nil', 1, 1), ('Char', 0, 0))
sys.setrecursionlimit(100000)
HEAD = '''(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The checked replacement (patch 0009) of Lean's {name}, generated by lerefl.py
   (do not edit; rerun: python3 audit/bridge/roots/lerefl.py EXPORT $lerefl, with
   $lerefl of lists.sh and EXPORT the closure of run.sh check): Lean's proof term, printed by l2r.py, with
   {rules},
   so that the proof names no inductive that the import declares with a flag outside
   compose/trusted-assumptions.txt. *)
'''


class Unprinted(SystemExit):
    """A node that neither l2r.py nor this script's rules print (a projection of a structure with one field
    or of another inductive; a string literal whose constants the exports do not declare): the script
    stops, unless the reduce rule replaces a closed term around it."""


class Refuse(Exception):
    def __init__(self, flags, path):
        super().__init__(', '.join(sorted(flags)))
        self.flags, self.path = flags, path


class Export:
    """One export: its name, level and expression tables; its declarations go to the Gen by Lean name."""
    def __init__(self, path, idx, gen):
        self.path, self.names, self.levels, self.exprs = path, {0: []}, {0: ('zero',)}, {}
        for lineno, line in enumerate(open(path, encoding='utf-8'), 1):
            o = json.loads(line)
            if 'in' in o:
                if 'str' in o:
                    self.names[o['in']] = self.names[o['str']['pre']] + [o['str']['str']]
                else:
                    self.names[o['in']] = self.names[o['num']['pre']] + [('num', o['num']['i'])]
            elif 'il' in o:
                k = o['il']
                if 'succ' in o: self.levels[k] = ('succ', o['succ'])
                elif 'max' in o: self.levels[k] = ('max',) + tuple(o['max'])
                elif 'imax' in o: self.levels[k] = ('imax',) + tuple(o['imax'])
                elif 'param' in o: self.levels[k] = ('param', o['param'])
            elif 'ie' in o:
                self.exprs[o['ie']] = o
            elif 'inductive' in o:
                gen.add_group(self, o['inductive'], (idx, lineno))
            else:
                for kind in ('thm', 'def', 'axiom', 'opaque', 'quot'):
                    if kind in o:
                        gen.add_decl(self, kind, o[kind], (idx, lineno))
    def s(self, k):
        return l2r.lean_str(self.names[k])
    def uses(self, roots):
        """The constants (name index, universe level indices) that the expressions roots name."""
        out, stack, seen = set(), list(roots), set()
        while stack:
            k = stack.pop()
            if k in seen: continue
            seen.add(k)
            o = self.exprs[k]
            if 'const' in o: out.add((o['const']['name'], tuple(o['const']['us'])))
            elif 'app' in o: stack += [o['app']['fn'], o['app']['arg']]
            elif 'lam' in o: stack += [o['lam']['type'], o['lam']['body']]
            elif 'forallE' in o: stack += [o['forallE']['type'], o['forallE']['body']]
            elif 'letE' in o: stack += [o['letE']['type'], o['letE']['value'], o['letE']['body']]
            elif 'proj' in o: stack.append(o['proj']['struct'])
            elif 'mdata' in o: stack.append(o['mdata']['expr'])
            elif 'strVal' in o:
                # the import's term of the literal names the constants of STRING_USES, at level 0
                for c, n, _ in STRING_USES:
                    i = self.index(c)
                    if i is not None: out.add((i, (0,) * n))
        return out
    def index(self, name):
        """The index of the Lean name name in the name table, or None."""
        if not hasattr(self, 'ri'):
            self.ri = {l2r.lean_str(v): k for k, v in self.names.items()}
        return self.ri.get(name)


class Param(Exception):
    """A universe level with a parameter that the instance does not fix."""


def zero_at(ex, k, lsub):
    """Level k of export ex is 0, where universe parameter p (a name index) is 0 iff lsub[p]."""
    l = ex.levels[k]
    if l[0] == 'zero': return True
    if l[0] == 'succ': return False
    if l[0] == 'max': return zero_at(ex, l[1], lsub) and zero_at(ex, l[2], lsub)
    if l[0] == 'imax': return zero_at(ex, l[2], lsub)
    if l[1] in lsub: return lsub[l[1]]
    raise Param(ex.s(l[1]))


def lsub_of(lp, mask):
    return {p: bool(mask >> j & 1) for j, p in enumerate(lp)}


class Gen:
    def __init__(self, trusted, predeclared, checked):
        self.decl = {}    # Lean name -> (export, kind, declaration, position)
        self.group = {}   # Lean name of a type, constructor or recursor -> (group, role)
        self.trusted, self.pre, self.checked = trusted, predeclared, checked
        self.memo = {}
        self.ctors = {}   # Lean name of a constructor -> (export, its declaration)
        self.files, self.dir = {}, None   # Lean name of a checked replacement -> its FILE; the directory of the FILEs
    def checked_at(self, name, mask, comps=None):
        """The checked replacement of name at instance mask (not 0): the constant that its FILE (in the
        directory --out) registers as lean.<the import name of name at instance mask>.checked (gen_sparse.py
        poly's files register their instance 1 so), or None.  comps: the export's components of name (a
        numeric component, as the 0 of _private.<module>.0.<name>, joins the one before it without '_', so
        name.split('.') would give another import name); name.split('.') when not given."""
        f = self.files.get(name)
        path = os.path.join(self.dir, f) if f and f != '-' and self.dir else None
        if not path or not os.path.isfile(path): return None
        reg = l2r.rocq_name(comps or name.split('.')) + '_inst%d' % mask
        m = re.search(r'^Register\s+(\S+)\s+as\s+lean\.%s\.checked\.\s*$' % re.escape(reg),
                      open(path, encoding='utf-8').read(), re.M)
        return m.group(1) if m else None
    def add_decl(self, ex, kind, d, pos):
        self.decl.setdefault(ex.s(d['name']), (ex, kind, d, pos))
    def add_group(self, ex, ind, pos):
        t0 = ind['types'][0]
        key = ex.s(t0['name'])
        if key in self.group: return
        e = t0['type']
        while 'forallE' in ex.exprs[e]: e = ex.exprs[e]['forallE']['body']
        nt = len(t0.get('levelParams', []))
        g = dict(key=key, comps=ex.names[t0['name']], ex=ex, pos=pos, lp=t0.get('levelParams', []),
                 sort=ex.exprs[e].get('sort'), nctors=len(ind['ctors']),
                 fields=[c.get('numFields', 0) for c in ind['ctors']], single=len(ind['recs']) == 1,
                 motive=any(len(r.get('levelParams', [])) > nt for r in ind['recs']),
                 roots=[t['type'] for t in ind['types'] + ind['ctors']], ind=ind)
        for t in ind['ctors']:
            self.ctors.setdefault(ex.s(t['name']), (ex, t))
        for role, ts in (('type', ind['types']), ('ctor', ind['ctors']), ('rec', ind['recs'])):
            for t in ts:
                self.group[ex.s(t['name'])] = (g, role)
    def andable(self, g):
        """None when the and rule prints group g, else why it does not: one type, one constructor
        of n >= 1 fields, no index, no universe parameter, not recursive, in Prop with a recursor into every
        sort (so every field is a proof), one recursor of one motive and one minor premise, and no field type
        that names an earlier field."""
        if 'andable' in g: return g['andable']
        ind, ex, why = g['ind'], g['ex'], None
        t0, recs = ind['types'][0], ind['recs']
        if len(ind['types']) != 1: why = 'a mutual inductive'
        elif g['nctors'] != 1: why = '%d constructors' % g['nctors']
        elif t0.get('numIndices', 0): why = 'an inductive with indices'
        elif t0.get('isRec') or t0.get('numNested', 0): why = 'a recursive inductive'
        elif g['lp']: why = 'universe parameters'
        elif g['sort'] is None or not g['motive'] or not zero_at(ex, g['sort'], {}):
            why = 'not a proposition with a recursor into every sort'
        elif g['fields'][0] < 1: why = 'no field'
        elif len(recs) != 1 or recs[0].get('numMotives', 1) != 1 or recs[0].get('numMinors', 1) != 1 \
                or recs[0].get('numIndices', 0) or recs[0]['numParams'] != ind['ctors'][0]['numParams']:
            why = 'a recursor of another form'
        else:
            ct = ind['ctors'][0]
            k = ct['type']
            for j in range(ct['numParams']):
                k = binder(ex, k)[2]
            for i in range(ct['numFields']):
                _, ty, k = binder(ex, k)
                if refs(ex, ty, 0, i):
                    why = 'the type of field %d names an earlier field' % (i + 1)
                    break
        g['andable'] = why
        return why
    def pos(self, name):
        if name in self.decl: return self.decl[name][3]
        if name in self.group: return self.group[name][0]['pos']
        return None
    def rocq(self, comps, us_len, mask):
        """The plugin's Rocq name of the Lean constant comps used with us_len levels at instance mask."""
        name = l2r.lean_str(comps)
        if name in self.group and self.group[name][1] == 'rec' and self.group[name][0]['single']:
            # lean.ml declare_ind (l2r.py P.const): C[_inst<k>]_recl / _indl
            g = self.group[name][0]
            k, suffix = (mask >> 1, '_indl' if mask & 1 else '_recl') if us_len > len(g['lp']) else (mask, '_indl')
            return l2r.rocq_name(g['comps']) + ('_inst%d' % k if k else '') + suffix
        if comps == ['Eq']:
            return 'LeanImport.Lean.eq' + ('_inst1' if mask else '')
        if comps == ['Eq', 'refl']:
            return 'LeanImport.Lean.eq_refl' + ('_inst1' if mask else '')
        return l2r.rocq_name(comps) + ('_inst%d' % mask if mask else '')
    def flag_of(self, g, mask):
        """The import flag of instance mask of group g, outside LIST, or None."""
        if g['nctors'] == 0 or not g['motive'] or g['sort'] is None: return None
        try:
            if not zero_at(g['ex'], g['sort'], lsub_of(g['lp'], mask)): return None
        except Param:
            return None
        r = l2r.rocq_name(g['comps']) + ('_inst%d' % mask if mask else '')
        if r in self.pre: return None
        f = r + ('@definitional-UIP' if g['nctors'] == 1 and g['fields'] == [0] else '@unsafe-hierarchy')
        return None if f in self.trusted else f
    def node(self, ex, name_idx, us, lsub):
        """The node of a use: ('g', group, instance of the types) or ('d', name, instance)."""
        name = ex.s(name_idx)
        mask = sum(1 << j for j, l in enumerate(us) if zero_at(ex, l, lsub))
        if name in self.group:
            g, role = self.group[name]
            if role == 'rec' and len(us) > len(g['lp']): mask >>= 1
            return ('g', g['key'], mask)
        return ('d', name, mask)
    def children(self, n):
        if n[0] == 'g':
            g = self.group[n[1]][0]
            ex, lp, roots = g['ex'], g['lp'], g['roots']
        else:
            if n[1] in self.checked or n[1] not in self.decl: return []
            ex, kind, d, _ = self.decl[n[1]]
            lp, roots = d.get('levelParams', []), [d['type']] + ([d['value']] if 'value' in d else [])
        lsub = lsub_of(lp, n[2])
        out = []
        for c, us in ex.uses(roots):
            try:
                m = self.node(ex, c, us, lsub)
            except Param:
                continue
            if m != n: out.append(m)
        return out
    def reach(self, n):
        """The flags outside LIST that node n reaches (iterative post-order, memoised)."""
        if n in self.memo: return self.memo[n]
        stack = [(n, False)]
        while stack:
            m, done = stack.pop()
            if m in self.memo: continue
            if not done:
                stack.append((m, True))
                stack += [(c, False) for c in self.children(m) if c not in self.memo]
                continue
            s = set()
            if m[0] == 'g':
                f = self.flag_of(self.group[m[1]][0], m[2])
                if f: s.add(f)
            for c in self.children(m):
                s |= self.memo.get(c, frozenset())
            self.memo[m] = frozenset(s)
        return self.memo[n]


# The reduce rule: terms as tuples, independent of an export's tables, so that a
# definition of another export unfolds: ('bvar', i) ('sort', L) ('const', comps, (L, ..)) ('app', f, a)
# ('lam' | 'forallE', name comps, type, body) ('letE', name comps, type, value, body)
# ('proj', structure comps, i, term) ('natVal', s) ('strVal', s); levels ('zero') ('succ', L)
# ('max', L, L) ('imax', L, L) ('param', comps)
def t_level(ex, k, sub):
    l = ex.levels[k]
    if l[0] == 'zero': return ('zero',)
    if l[0] == 'param':
        c = tuple(ex.names[l[1]])
        return sub.get(c, ('param', c))
    return (l[0],) + tuple(t_level(ex, x, sub) for x in l[1:])


def t_of(ex, k, sub, memo):
    """Node k of export ex as a term, each universe parameter p of sub replaced by sub[p]."""
    if k in memo: return memo[k]
    o = ex.exprs[k]
    nm = lambda n: tuple(ex.names.get(n, ['x']))
    if 'bvar' in o: r = ('bvar', o['bvar'])
    elif 'sort' in o: r = ('sort', t_level(ex, o['sort'], sub))
    elif 'const' in o:
        r = ('const', tuple(ex.names[o['const']['name']]), tuple(t_level(ex, u, sub) for u in o['const']['us']))
    elif 'app' in o: r = ('app', t_of(ex, o['app']['fn'], sub, memo), t_of(ex, o['app']['arg'], sub, memo))
    elif 'lam' in o or 'forallE' in o:
        b = 'lam' if 'lam' in o else 'forallE'
        d = o[b]
        r = (b, nm(d['name']), t_of(ex, d['type'], sub, memo), t_of(ex, d['body'], sub, memo))
    elif 'letE' in o:
        d = o['letE']
        r = ('letE', nm(d['name']), t_of(ex, d['type'], sub, memo), t_of(ex, d['value'], sub, memo),
             t_of(ex, d['body'], sub, memo))
    elif 'proj' in o:
        d = o['proj']
        r = ('proj', tuple(ex.names[d['typeName']]), d['idx'], t_of(ex, d['struct'], sub, memo))
    elif 'natVal' in o: r = ('natVal', o['natVal'])
    elif 'strVal' in o: r = ('strVal', o['strVal'])
    elif 'mdata' in o: r = t_of(ex, o['mdata']['expr'], sub, memo)
    else: raise Unprinted('not handled: %s' % json.dumps(o)[:200])
    memo[k] = r
    return r


def t_inst(t, v, d, memo):
    """t with bound variable d replaced by the closed term v (and the ones above it lowered)."""
    key = (id(t), d)
    if key in memo: return memo[key][1]
    h = t[0]
    if h == 'bvar':
        i = t[1]
        r = v if i == d else ('bvar', i - 1) if i > d else t
    elif h == 'app': r = ('app', t_inst(t[1], v, d, memo), t_inst(t[2], v, d, memo))
    elif h in ('lam', 'forallE'): r = (h, t[1], t_inst(t[2], v, d, memo), t_inst(t[3], v, d + 1, memo))
    elif h == 'letE': r = (h, t[1], t_inst(t[2], v, d, memo), t_inst(t[3], v, d, memo), t_inst(t[4], v, d + 1, memo))
    elif h == 'proj': r = (h, t[1], t[2], t_inst(t[3], v, d, memo))
    else: r = t
    memo[key] = (t, r)
    return r


def t_spine(t):
    args = []
    while t[0] == 'app':
        args.append(t[2])
        t = t[1]
    args.reverse()
    return t, args


def t_app(f, args):
    for a in args:
        f = ('app', f, a)
    return f


def t_step(gen, t, budget):
    """One weak-head step of the closed term t, or None (t is stuck: a constructor, a variable-free normal
    form, a theorem, an axiom, an opaque constant, ..)."""
    f, args = t_spine(t)
    if f[0] == 'lam' and args:
        return t_app(t_inst(f[3], args[0], 0, {}), args[1:])
    if f[0] == 'letE':
        return t_app(t_inst(f[4], f[3], 0, {}), args)
    if f[0] == 'const':
        name = l2r.lean_str(list(f[1]))
        if name in gen.checked or name not in gen.decl: return None
        ex, kind, d, _ = gen.decl[name]
        lp = d.get('levelParams', [])
        if kind != 'def' or len(lp) != len(f[2]): return None
        return t_app(t_of(ex, d['value'], {tuple(ex.names[q]): l for q, l in zip(lp, f[2])}, {}), args)
    if f[0] == 'proj':
        s = f[3]
        while True:
            budget[0] -= 1
            if budget[0] < 0: return None
            n = t_step(gen, s, budget)
            if n is None: break
            s = n
        c, cargs = t_spine(s)
        if c[0] != 'const': return None
        ex, ct = gen.ctors.get(l2r.lean_str(list(c[1])), (None, None))
        if ct is None or ex.s(ct['induct']) != l2r.lean_str(list(f[1])) or \
                len(cargs) != ct['numParams'] + ct['numFields'] or f[2] >= ct['numFields']:
            return None
        return t_app(cargs[ct['numParams'] + f[2]], args)
    return None


def t_zero(l, lc):
    if l[0] == 'zero': return True
    if l[0] == 'succ': return False
    if l[0] == 'max': return t_zero(l[1], lc) and t_zero(l[2], lc)
    if l[0] == 'imax': return t_zero(l[2], lc)
    if l[1] in lc: return lc[l[1]]
    raise Param(l2r.lean_str(list(l[1])))


def t_flags(gen, t, lc):
    """The flags outside LIST that the constants of t reach (universe parameter p is 0 iff lc[p])."""
    out, stack, seen = set(), [t], set()
    while stack:
        u = stack.pop()
        if id(u) in seen: continue
        seen.add(id(u))
        h = u[0]
        if h == 'const':
            name = l2r.lean_str(list(u[1]))
            mask = sum(1 << j for j, l in enumerate(u[2]) if t_zero(l, lc))
            if name in gen.group:
                g, role = gen.group[name]
                if role == 'rec' and len(u[2]) > len(g['lp']): mask >>= 1
                out |= gen.reach(('g', g['key'], mask))
            else:
                out |= gen.reach(('d', name, mask))
        elif h == 'app': stack += [u[1], u[2]]
        elif h in ('lam', 'forallE'): stack += [u[2], u[3]]
        elif h == 'letE': stack += [u[2], u[3], u[4]]
        elif h == 'proj': stack.append(u[3])
        elif h == 'strVal': stack += [('const', tuple(c.split('.')), (('zero',),) * n) for c, n, _ in STRING_USES]
    return out


def t_intern(ex, t):
    """The node of export ex for term t (new names, levels and nodes added to its tables)."""
    if not hasattr(ex, 'rn'):
        ex.rn = {tuple(v): k for k, v in ex.names.items()}
        ex.rl, ex.re = {}, {}
        ex.nx = [max(ex.names) + 1, max(ex.levels) + 1, max(ex.exprs) + 1]
    def name(c):
        if c not in ex.rn:
            ex.rn[c] = ex.nx[0]
            ex.names[ex.nx[0]] = list(c)
            ex.nx[0] += 1
        return ex.rn[c]
    def level(l):
        if l == ('zero',): return 0
        if l in ex.rl: return ex.rl[l]
        v = ('param', name(l[1])) if l[0] == 'param' else (l[0],) + tuple(level(x) for x in l[1:])
        k = ex.nx[1]
        ex.nx[1] += 1
        ex.levels[k] = v
        ex.rl[l] = k
        return k
    memo = {}
    def go(u):
        if id(u) in memo: return memo[id(u)][1]
        h = u[0]
        if h == 'bvar': o = {'bvar': u[1]}
        elif h == 'sort': o = {'sort': level(u[1])}
        elif h == 'const': o = {'const': {'name': name(u[1]), 'us': [level(l) for l in u[2]]}}
        elif h == 'app': o = {'app': {'fn': go(u[1]), 'arg': go(u[2])}}
        elif h in ('lam', 'forallE'): o = {h: {'name': name(u[1]), 'type': go(u[2]), 'body': go(u[3]), 'binderInfo': 'default'}}
        elif h == 'letE': o = {'letE': {'name': name(u[1]), 'type': go(u[2]), 'value': go(u[3]), 'body': go(u[4]), 'nondep': False}}
        elif h == 'proj': o = {'proj': {'typeName': name(u[1]), 'idx': u[2], 'struct': go(u[3])}}
        else: o = {h: u[1]}
        key = json.dumps(o, sort_keys=True)
        if key not in ex.re:
            o['ie'] = ex.nx[2]
            ex.exprs[ex.nx[2]] = o
            ex.re[key] = ex.nx[2]
            ex.nx[2] += 1
        memo[id(u)] = (u, ex.re[key])
        return ex.re[key]
    return go(t)


def loose(ex, k):
    """1 + the largest loose bound variable of node k of export ex (0: closed)."""
    if not hasattr(ex, 'lo'): ex.lo = {}
    if k in ex.lo: return ex.lo[k]
    o = ex.exprs[k]
    if 'bvar' in o: r = o['bvar'] + 1
    elif 'app' in o: r = max(loose(ex, o['app']['fn']), loose(ex, o['app']['arg']))
    elif 'lam' in o or 'forallE' in o:
        d = o.get('lam') or o.get('forallE')
        r = max(loose(ex, d['type']), loose(ex, d['body']) - 1)
    elif 'letE' in o:
        d = o['letE']
        r = max(loose(ex, d['type']), loose(ex, d['value']), loose(ex, d['body']) - 1)
    elif 'proj' in o: r = loose(ex, o['proj']['struct'])
    elif 'mdata' in o: r = loose(ex, o['mdata']['expr'])
    else: r = 0
    ex.lo[k] = r
    return r


def binder(ex, k):
    """The (name, type, body) of the forallE node k of export ex (under its mdata)."""
    while 'mdata' in ex.exprs[k]: k = ex.exprs[k]['mdata']['expr']
    d = ex.exprs[k].get('forallE')
    if d is None: raise Unprinted('the and rule: not a forallE node: %s' % json.dumps(ex.exprs[k])[:200])
    return d['name'], d['type'], d['body']


def refs(ex, k, lo, hi):
    """Node k of export ex names a loose bound variable i with lo <= i < hi."""
    memo = {}
    def go(k, d):
        if (k, d) in memo: return memo[(k, d)]
        o = ex.exprs[k]
        if loose(ex, k) <= lo + d: r = False
        elif 'bvar' in o: r = lo + d <= o['bvar'] < hi + d
        elif 'app' in o: r = go(o['app']['fn'], d) or go(o['app']['arg'], d)
        elif 'lam' in o or 'forallE' in o:
            b = o['lam'] if 'lam' in o else o['forallE']
            r = go(b['type'], d) or go(b['body'], d + 1)
        elif 'letE' in o: r = go(o['letE']['type'], d) or go(o['letE']['value'], d) or go(o['letE']['body'], d + 1)
        elif 'proj' in o: r = go(o['proj']['struct'], d)
        elif 'mdata' in o: r = go(o['mdata']['expr'], d)
        else: r = False
        memo[(k, d)] = r
        return r
    return go(k, 0)


def and_field(t, i, n):
    """Field i (from 0) of the nested And t of n fields (the and rule) as And's destructuring lets."""
    for _ in range(i):
        t = '(let (_, pj) := %s in pj)' % t
    return t if i == n - 1 else '(let (pj, _) := %s in pj)' % t


class Q(l2r.P):
    """l2r.py's printer with the rules, for one export at one universe instance."""
    def __init__(self, ex, gen, job, lsub):
        super().__init__(ex.names, ex.levels, ex.exprs, {})
        self.ex, self.gen, self.job, self.lsub = ex, gen, job, lsub
    def zero(self, k):
        try:
            return zero_at(self.ex, k, self.lsub)
        except Param as e:
            raise Refuse(set(), self.job.path + ['a use at the universe parameter %s' % e])
    def target(self, name, us_len=0, mask=0):
        """The Rocq name of a rule's target, or None when the exports do not declare it before NAME."""
        p = self.gen.pos(name)
        if p is None or p >= self.job.pos: return None
        return self.gen.rocq(name.split('.'), us_len, mask)
    def const(self, c):
        gen, job = self.gen, self.job
        comps = self.names[c['name']]
        name = l2r.lean_str(comps)
        mask = sum(1 << j for j, l in enumerate(c['us']) if self.zero(l))
        if name in gen.checked:
            if mask:
                r = gen.checked_at(name, mask, comps)
                if r is None:
                    raise SystemExit('%s: the checked replacement %s used at instance %d: not handled (its file registers'
                                     ' no lean.%s_inst%d.checked)' % (job.name, name, mask, l2r.rocq_name(comps), mask))
                return r
            return gen.checked[name]
        if name in ('PUnit', 'PUnit.unit') and mask & 1:
            t = self.target('True' if name == 'PUnit' else 'True.intro')
            if t:
                job.use('punit')
                return t
        try:
            flags = gen.reach(gen.node(self.ex, c['name'], c['us'], self.lsub))
        except Param as e:
            raise Refuse(set(), job.path + ['%s at the universe parameter %s' % (name, e)])
        if not flags:
            return gen.rocq(comps, len(c['us']), mask)
        if name in gen.group:
            return job.andform(name, mask, flags)
        return job.copy(name, mask, flags)
    def named(self, name, us_len, mask):
        """The print of the Lean constant name used with us_len levels at instance mask (a constant of the
        import's term of a string literal), by the rules of const: its checked replacement, its Rocq name
        when it reaches no flag, else its copy; None when the exports do not declare it before NAME."""
        gen = self.gen
        if self.target(name, us_len, mask) is None: return None
        if name in gen.checked:
            return gen.checked_at(name, mask) if mask else gen.checked[name]
        flags = gen.reach(('g', gen.group[name][0]['key'], mask) if name in gen.group else ('d', name, mask))
        if not flags:
            return gen.rocq(name.split('.'), us_len, mask)
        return self.job.copy(name, mask, flags)
    def pr(self, k, ctx):
        o = self.exprs[k]
        if ('app' in o or 'const' in o or 'proj' in o) and loose(self.ex, k) == 0:
            mark = self.job.mark()
            try:
                return self.pr1(k, ctx)
            except (Refuse, Unprinted) as e:
                self.job.back(mark)
                r = self.job.reduce(self, k)
                if r is None:
                    raise e
                self.job.use('reduce')
                return self.pr1(r, ctx)
        return self.pr1(k, ctx)
    def pr1(self, k, ctx):
        o = self.exprs[k]
        if 'app' in o:
            fn, args = k, []
            while 'app' in self.exprs[fn]:
                args.append(self.exprs[fn]['app']['arg'])
                fn = self.exprs[fn]['app']['fn']
            args.reverse()
            f = self.exprs[fn]
            if 'const' in f and self.ex.s(f['const']['name']) == 'Std.le_refl._simp_1' and len(args) == 4:
                t = [self.target('eq_true'), self.target('LE.le', 1, 1), self.target('Nat.le.refl')]
                if all(t) and (self.pr(args[0], ctx), self.pr(args[1], ctx)) == ('Nat', 'instLENat'):
                    a = self.pr(args[3], ctx)
                    self.job.use('le_refl')
                    return '(@%s (@%s Nat instLENat %s %s) (@%s %s))' % (t[0], t[1], a, a, t[2], a)
        if 'strVal' in o:
            # the import's term of the literal, each of its constants printed by the rules
            t = [self.named(c, n, m) for c, n, m in STRING_USES]
            if all(t):
                return l2r.string_lit(o['strVal'], t)
        if 'proj' in o:
            # (the and rule) field i of a structure that the and rule prints as the nested And
            d = o['proj']
            g = self.gen.group.get(self.ex.s(d['typeName']))
            if g and g[1] == 'type' and self.gen.andable(g[0]) is None and d['idx'] < g[0]['fields'][0] \
                    and self.gen.reach(('g', g[0]['key'], 0)):
                why = self.job.and_refusal()
                if why is not None:
                    raise Refuse(self.gen.reach(('g', g[0]['key'], 0)), self.job.path + [
                        'a projection of %s (the and rule: %s)' % (self.ex.s(d['typeName']), why)])
                self.job.use('and')
                return and_field(self.pr(d['struct'], ctx), d['idx'], g[0]['fields'][0])
        if 'proj' in o:
            # field i of a structure with one constructor of n >= 2 fields, as Rocq's destructuring
            # let `(let (_, .., pj, .., _) := t in pj)`: Rocq infers the inductive and its instance from the type
            # of t (the plugin's translation retypes t as well, lean.ml Proj), and elaborates it with the
            # primitive projection of a record or as a match, the two terms of the plugin
            d = o['proj']
            g = self.gen.group.get(self.ex.s(d['typeName']))
            if g and g[1] == 'type' and g[0]['nctors'] == 1 and 2 <= g[0]['fields'][0] and d['idx'] < g[0]['fields'][0]:
                pats = ', '.join('pj' if j == d['idx'] else '_' for j in range(g[0]['fields'][0]))
                return '(let (%s) := %s in pj)' % (pats, self.pr(d['struct'], ctx))
        if 'proj' in o or 'strVal' in o:
            raise Unprinted('%s: not handled (a %s node, through %s)' % (
                self.job.name, 'projection' if 'proj' in o else 'string', ' -> '.join(self.job.path)))
        return super().pr(k, ctx)


class Job:
    """The replacement of one theorem NAME: the rules it uses and its local copies."""
    def __init__(self, gen, name, checked):
        self.gen, self.name, self.checked = gen, name, checked
        self.pos = gen.pos(name)
        self.count, self.copies, self.path = {}, {}, [name]
    def use(self, rule):
        self.count[rule] = self.count.get(rule, 0) + 1
    def mark(self):
        return (len(self.copies), dict(self.count), len(self.path))
    def back(self, m):
        for key in list(self.copies)[m[0]:]:
            del self.copies[key]
        self.count = m[1]
        del self.path[m[2]:]
    def reduce(self, q, k):
        """The reduce rule: node k of q's export (closed) as the node of its first weak-head reduct that
        reaches no flag, or None."""
        lc = {tuple(q.ex.names[p]): v for p, v in q.lsub.items()}
        budget = [REDUCE_STEPS]
        try:
            t = t_of(q.ex, k, {}, {})
            while t_flags(self.gen, t, lc):
                budget[0] -= 1
                n = t_step(self.gen, t, budget) if budget[0] >= 0 else None
                if n is None:
                    return None
                t = n
        except (Param, Unprinted):
            return None
        return t_intern(q.ex, t)
    def copy(self, name, mask, flags):
        what = name + ('@%d' % mask if mask else '')
        if (name, mask) in self.copies: return self.copies[(name, mask)][0]
        if len(self.path) == 1 and self.path[0] == '(statement)' or name not in self.gen.decl \
                or self.gen.decl[name][1] not in ('thm', 'def'):
            raise Refuse(flags, self.path + [what])
        ex, kind, d, _ = self.gen.decl[name]
        self.path.append(what)
        p = Q(ex, self.gen, self, lsub_of(d.get('levelParams', []), mask))
        ty, val = p.pr(d['type'], []), p.pr(d['value'], [])
        self.path.pop()
        r = '%s_c%d' % (self.checked, 1 + sum(1 for v in self.copies.values() if v[1] != 'and'))
        self.copies[(name, mask)] = (r, kind, ty, val, what)
        self.use('copy')
        return r
    def and_refusal(self):
        """Why the and rule may not print at the current path, or None: a use in the statement of
        NAME, or in the body of a definition NAME (directly or through copied definitions, no theorem's proof
        between), both of which the import compares with Lean's."""
        if len(self.path) == 1 and self.path[0] == '(statement)':
            return 'a use in the statement of %s' % self.name
        kind = lambda p: self.gen.decl.get(re.sub(r'@\d+$', '', p), (None, None))[1]
        if kind(self.name) == 'def' and not any(kind(p) == 'thm' for p in self.path[1:]):
            return 'a use in the body of the definition %s, which the import compares with Lean\'s' % self.name
        return None
    def andform(self, name, mask, flags):
        """The and rule: the local definition of the structure, constructor or recursor name at
        instance mask (bit 0: a recursor's motive in Prop), made on its first use; a group that andable does
        not accept, or a use in the statement of NAME, is refused."""
        gen = self.gen
        g, role = gen.group[name]
        what = name + ('@%d' % mask if mask else '')
        why = gen.andable(g)
        if why is None:
            why = self.and_refusal()
        if why is not None:
            raise Refuse(flags, self.path + ['%s (the and rule: %s)' % (what, why)])
        if (name, mask) in self.copies: return self.copies[(name, mask)][0]
        ex, ind = g['ex'], g['ind']
        ct, rec = ind['ctors'][0], ind['recs'][0]
        np, nf = ct['numParams'], ct['numFields']
        p = Q(ex, gen, self, lsub_of(rec.get('levelParams', []), mask) if role == 'rec' else {})
        t_and, t_intro = p.target('And'), p.target('And.intro')
        if not (t_and and t_intro):
            raise Refuse(flags, self.path + ['%s (the and rule: the exports do not declare And and And.intro before %s)'
                                             % (what, self.name)])
        self.path.append(what)
        k, ctx, ps, fs = ct['type'], [], [], []
        for j in range(np):
            nm, ty, k = binder(ex, k)
            x = p.fresh(nm, ctx)
            ps.append('(%s : %s)' % (x, p.pr(ty, ctx)))
            ctx.append(x)
        for i in range(nf):
            nm, ty, k = binder(ex, k)
            x = p.fresh(nm, ctx)
            fs.append((x, p.pr(ty, ctx)))
            ctx.append(x)
        xs, ts = [x for x, _ in fs], [t for _, t in fs]
        def nest(ts):
            return ts[0] if len(ts) == 1 else '(@%s %s %s)' % (t_and, ts[0], nest(ts[1:]))
        def intro(xs, ts):
            return xs[0] if len(xs) == 1 else '(@%s %s %s %s %s)' % (t_intro, ts[0], nest(ts[1:]), xs[0], intro(xs[1:], ts[1:]))
        def lam(bs, body):
            return '(fun %s => %s)' % (' '.join(bs), body) if bs else body
        if role == 'type':
            ty, val, desc = p.pr(ind['types'][0]['type'], []), lam(ps, nest(ts)), 'structure'
        elif role == 'ctor':
            ty, val, desc = p.pr(ct['type'], []), lam(ps + ['(%s : %s)' % f for f in fs], intro(xs, ts)), 'constructor'
        else:
            # the recursor's binders: the parameters, the motive, the minor premise and the major premise
            k, ctx, bs = rec['type'], [], []
            for j in range(np + 3):
                nm, bty, k = binder(ex, k)
                x = p.fresh(nm, ctx)
                bs.append('(%s : %s)' % (x, p.pr(bty, ctx)))
                ctx.append(x)
            ty = p.pr(rec['type'], [])
            val = lam(bs, '(%s %s)' % (ctx[-2], ' '.join(and_field(ctx[-1], i, nf) for i in range(nf))))
            desc = 'recursor'
        self.path.pop()
        r = '%s_a%d' % (self.checked, 1 + sum(1 for v in self.copies.values() if v[1] == 'and'))
        self.copies[(name, mask)] = (r, 'and', ty, val, '%s %s (%d field%s)' % (desc, what, nf, 's' if nf > 1 else ''))
        self.use('and')
        return r
    def text(self, regs, names, ty, val, kind='thm'):
        """FILE's text: the lemma CHECKED (this job's proof) and one Register for each import name in regs
        (the NAMEs of one statement, names)."""
        rules = []
        for rule in ('le_refl', 'punit', 'copy', 'reduce', 'and'):
            if rule in self.count:
                sel = [v for v in self.copies.values() if (v[1] == 'and') == (rule == 'and')]
                what = ', '.join('%s %s' % (r, w) for r, _, _, _, w in sel)
                rules.append(RULES[rule].format(n=len(sel) if rule in ('copy', 'and') else self.count[rule], what=what))
        name = names[0] if len(names) == 1 else '%s (one statement, one file: the lemma is registered for each)' \
            % ' and '.join(names)
        out = HEAD.format(name=name, rules=';\n   '.join(rules))
        if kind == 'def':
            out = out.replace("Lean's proof term", "Lean's body").replace('the proof names', 'the body names')
        for r, ckind, cty, cval, what in self.copies.values():
            if ckind == 'and':
                out += '(* Lean\'s %s, by the and rule: %s *)\nDefinition %s : %s :=\n  %s.\n' % (what, {
                    'structure': 'the nested And of its field types',
                    'constructor': 'nested And.intro of its fields',
                    'recursor': 'its minor premise applied to the fields of the major premise'}[what.split()[0]], r, cty, cval)
            elif ckind == 'def':
                out += '(* Lean\'s definition %s *)\nDefinition %s : %s :=\n  %s.\n' % (what, r, cty, cval)
            else:
                out += '(* Lean\'s theorem %s *)\nDefinition %s : %s.\nProof.\n  exact %s.\nQed.\n' % (what, r, cty, cval)
        if kind == 'def':
            out += 'Definition %s : %s :=\n  %s.\n' % (self.checked, ty, val)
        else:
            out += 'Definition %s : %s.\nProof.\n  exact %s.\nQed.\n' % (self.checked, ty, val)
        return out + \
            ''.join('Register %s as lean.%s.checked.\n' % (self.checked, reg) for reg in regs)


def auto_entries(gen, roots, given):
    """--auto: the entries (NAME, FILE, CHECKED) for the closure of roots, besides given (a dict of the
    checked names given), and the lines that say why a reached constant that reaches a flag is none."""
    def flagged_reach(checked):
        gen.checked, gen.memo = checked, {}
        seen, stack, out = set(), [('d', r, 0) for r in roots], []
        while stack:
            n = stack.pop()
            if n in seen: continue
            seen.add(n)
            if n[0] == 'd' and gen.reach(n):
                out.append(n[1])
            stack += [c for c in gen.children(n) if c not in seen]
        return out
    def own(name, which):
        ex, kind, d, _ = gen.decl[name]
        roots_ = [d['type']] if which == 'type' else [d['value']]
        fl = set()
        for u, us in ex.uses(roots_):
            try:
                fl |= gen.reach(gen.node(ex, u, us, {}))
            except Param:
                pass
        return fl
    notes, cand = {}, []
    for n in flagged_reach(dict(given)):
        if n not in gen.decl:
            continue
        ex, kind, d, _ = gen.decl[n]
        if kind not in ('thm', 'def'):
            notes[n] = 'a %s constant' % kind
        elif d.get('levelParams'):
            notes[n] = 'a %s with universe parameters' % ('theorem' if kind == 'thm' else 'definition')
        else:
            cand.append(n)
    # a fixed point: the candidates checked, those whose type reaches a flag leave (their statement needs it)
    while True:
        gen.checked, gen.memo = dict(given, **{n: '-' for n in cand}), {}
        out = [n for n in cand if own(n, 'type')]
        if not out:
            break
        for n in out:
            notes[n] = 'its type reaches a flag'
        cand = [n for n in cand if n not in out]
    # with the candidates checked, one whose value reaches no flag needs none (its constants are replaced)
    ents = [n for n in cand if own(n, 'value')]
    # only the entries that the roots reach once the entries are replaced: an entry's value is not walked
    # (it is replaced), its type is (an entry that a type names is replaced too)
    es, gen.checked, gen.memo = set(ents), dict(given), {}
    seen, stack, used = set(), [('d', r, 0) for r in roots], set()
    while stack:
        n = stack.pop()
        if n in seen: continue
        seen.add(n)
        if n[0] == 'd' and n[1] in es:
            used.add(n[1])
            ex, kind, d, _ = gen.decl[n[1]]
            lsub = lsub_of(d.get('levelParams', []), n[2])
            for c, us in ex.uses([d['type']]):
                try:
                    m = gen.node(ex, c, us, lsub)
                except Param:
                    continue
                if m not in seen: stack.append(m)
            continue
        stack += [c for c in gen.children(n) if c not in seen]
    for n in ents:
        if n not in used:
            notes[n] = 'not reached once the entries are replaced'
    ents = [n for n in ents if n in used]
    order = {n: i for i, n in enumerate(gen.decl)}
    ents.sort(key=lambda n: order[n])
    gen.checked, gen.memo = dict(given, **{n: '-' for n in ents}), {}
    flags = {}
    for n in notes:
        flags[n] = gen.reach(('d', n, 0))
    lines = ['%s: not an entry, %s (%s)' % (n, notes[n], ', '.join(sorted(flags[n])) or 'none outside the list')
             for n in sorted(notes, key=lambda n: order.get(n, 0))]
    out = []
    for n in ents:
        ex, kind, d, _ = gen.decl[n]
        r = l2r.rocq_name(ex.names[d['name']])
        out.append((n, r + '.v', r + '_checked'))
    return out, lines


def root_report(gen, roots, checked, written):
    """--auto: for each ROOT, the flags it still reaches with the written entries replaced."""
    gen.checked, gen.memo = checked, {}
    for r in roots:
        fl = gen.reach(('d', r, 0))
        if not fl:
            print('%s: reaches no import flag outside the list (%d entries written)' % (r, written))
            continue
        # a path to one flag: the first child that reaches one, from r on
        path, n = [r], ('d', r, 0)
        while n[0] == 'd':
            nxt = next((c for c in gen.children(n) if gen.reach(c)), None)
            if nxt is None: break
            n = nxt
            path.append(n[1] + ('@%d' % n[2] if n[2] else ''))
        print('%s: still reaches %s (through %s)' % (r, ', '.join(sorted(fl)), ' -> '.join(path)))


def entry(e, default_checked):
    m = re.fullmatch(r"([^=]+)=([A-Za-z0-9_]+\.v|-)(?::([A-Za-z0-9_'.]+))?", e)
    if not m or not (m.group(3) or default_checked):
        raise SystemExit('not NAME=FILE:CHECKED: ' + e)
    n = m.group(1)
    return n, m.group(2), m.group(3) or l2r.rocq_name(n.split('.')) + '_checked'


def main():
    args, opts, withs = sys.argv[1:], {}, []
    rest = []
    while args:
        a = args.pop(0)
        if a == '--check': opts['check'] = True
        elif a in ('--out', '--trusted', '--lean-v', '--auto', '--pairs'): opts[a] = args.pop(0)
        elif a == '--with': withs.append(entry(args.pop(0), True))
        else: rest.append(a)
    if len(rest) < (1 if '--auto' in opts else 2):
        raise SystemExit(__doc__)
    entries = [entry(e, False) for e in rest[1:]]
    trusted = set()
    for line in open(opts.get('--trusted', os.path.join(HERE, '..', 'compose', 'trusted-assumptions.txt')), encoding='utf-8'):
        f = line.split('#')[0].split()
        if f: trusted.add(f[0].rsplit('.', 1)[-1] if '@' not in f[0] else f[0].split('@')[0].rsplit('.', 1)[-1] + '@' + f[0].split('@', 1)[1])
    pre = set()
    if '--lean-v' in opts:
        for m in re.finditer(r'Register\s+\S+\s+as\s+lean\.([^\s]+?)\.(?:\s|$)', open(opts['--lean-v'], encoding='utf-8').read()):
            pre.add(m.group(1).replace('.', '_'))
    gen = Gen(trusted, pre, {n: c for n, _, c in withs + entries})
    gen.files, gen.dir = {n: f for n, f, _ in withs + entries}, opts.get('--out', HERE)
    exports = [Export(p, i, gen) for i, p in enumerate(rest[0].split(','))]
    auto = opts.get('--auto', '').split(',') if '--auto' in opts else []
    for r in auto:
        if r not in gen.decl:
            raise SystemExit('not in the exports: ' + r)
    if auto:
        given = {n: c for n, _, c in withs + entries}
        more, notes = auto_entries(gen, auto, given)
        for line in notes:
            print(line)
        entries += [e for e in more if e[0] not in given]
        gen.checked, gen.memo = {n: c for n, _, c in withs + entries}, {}
        gen.files = {n: f for n, f, _ in withs + entries}
        print('auto: %d entries for %s' % (len(entries), ', '.join(auto)))
    out_dir = opts.get('--out', HERE)
    check, bad, refused, ren, gen_files = opts.get('check'), 0, 0, {}, set()
    # each entry's statement, flags and proof (or its refusal), before any file is written
    res = []
    for n, f, c in entries:
        if n not in gen.decl:
            raise SystemExit('not in the exports: ' + n)
        ex, kind, d, _ = gen.decl[n]
        if kind not in ('thm', 'def') or d.get('levelParams'):
            print('%s: a %s%s, not a theorem or definition without universe parameters' % (n, kind, ' with universe parameters' if d.get('levelParams') else ''))
            sys.exit(2)
        reg = l2r.rocq_name(ex.names[d['name']])
        ren[reg] = c
        gen_files.add(f)
        job, ty, val, flags = Job(gen, n, c), None, None, set()
        try:
            job.path = ['(statement)']
            ty = Q(ex, gen, job, {}).pr(d['type'], [])
            job.path = [n]
            # the flags that NAME's own type and value reach (NAME itself counts as checked for the others)
            for u, us in ex.uses([d['type'], d['value']]):
                flags |= gen.reach(gen.node(ex, u, us, {}))
            if not flags:
                print('%s: its %s reaches no import flag outside the list: it needs no replacement' % (n, 'proof' if kind == 'thm' else 'body'))
                if auto:
                    ren.pop(reg, None)
                    continue
                sys.exit(2)
            val = Q(ex, gen, job, {}).pr(d['value'], [])
        except Refuse as e:
            job = e
        res.append((n, f, c, reg, ty, val, flags, job, kind))
    if auto:
        first = {}
        for i, r in enumerate(res):
            if r[8] == 'thm' and r[4] is not None:
                if r[4] in first:
                    f0, c0 = first[r[4]]
                    res[i] = (r[0], f0, c0) + r[3:]
                    ren[r[3]] = c0
                else:
                    first[r[4]] = (r[1], r[2])
    # one statement, one file: the entries of each FILE, in the order of the arguments
    by_file, stmt_file = {}, {}
    for r in res:
        by_file.setdefault(r[1], []).append(r)
    for f, rs in by_file.items():
        names = ' and '.join(r[0] for r in rs)
        if len({r[2] for r in rs}) > 1:
            print('%s: %s name %s: one file, one CHECKED' % (f, names, ' and '.join(sorted({r[2] for r in rs}))))
            sys.exit(2)
        if len(rs) > 1 and any(r[8] == 'def' for r in rs):
            print('%s: %s: a definition has a file of its own' % (f, names))
            sys.exit(2)
        if len({r[4] for r in rs}) > 1:
            print('%s: %s have different statements: one file for each statement' % (f, names))
            sys.exit(2)
        ty = rs[0][4]
        if rs[0][8] == 'def':
            continue
        if ty is not None and ty in stmt_file:
            print('%s: the same statement as %s (%s): one statement, one file: list %s=%s:%s' % (
                rs[0][0], stmt_file[ty][0], stmt_file[ty][1], rs[0][0], stmt_file[ty][1], stmt_file[ty][2]))
            sys.exit(2)
        if ty is not None:
            stmt_file[ty] = (rs[0][0], f, rs[0][2])
    written, pairs = {}, []
    for f, rs in by_file.items():
        ok = [r for r in rs if not isinstance(r[7], Refuse)]
        for n, _, _, _, _, _, _, e, _ in rs:
            if not isinstance(e, Refuse):
                continue
            why = '%s (%s; through %s)' % (REASON, ', '.join(sorted(e.flags)) or 'none named', ' -> '.join(e.path))
            if ok:
                print('%s: its own proof %s; %s proves its statement with the proof of %s' % (n, why, f, ok[0][0]))
            else:
                print('%s: refused, %s' % (n, why))
                refused += 1
        if not ok:
            continue
        written.update({r[0]: r[2] for r in rs})
        pairs.append('%s=%s:%s' % (rs[0][0], f, rs[0][2]) if len(rs) == 1 else
                     ' '.join(['@alone=' + f] + ['%s=-:%s' % (r[0], r[2]) for r in rs]))
        n, _, c, _, ty, val, _, job, kind = ok[0]
        names = [r[0] for r in rs]
        flags = set().union(*(r[6] for r in ok))
        text = job.text([r[3] for r in rs], names, ty, val, kind)
        path = os.path.join(out_dir, f)
        rules = ', '.join('%s %d' % (r, job.count[r]) for r in ('le_refl', 'punit', 'copy', 'reduce', 'and') if r in job.count)
        if len(rs) > 1:
            rules += '; one statement, %d names registered' % len(rs)
        if check:
            old = open(path, encoding='utf-8').read() if os.path.exists(path) else None
            print('%s: %s (%s; flags avoided: %s)' % (f, 'up to date' if old == text else 'DIFFERS from lerefl.py\'s output', rules, ', '.join(sorted(flags))))
            bad += old != text
        else:
            with open(path, 'w', encoding='utf-8') as out:
                out.write(text)
            print('%s: %s, %d bytes, rules used: %s; flags avoided: %s%s' % (
                f, ' and '.join(names), len(text.encode()), rules, ', '.join(sorted(flags)),
                ''.join('; %s %s of %s' % ('and' if k == 'and' else 'copy', r, w) for r, k, _, _, w in job.copies.values())))
    # the other files of DIR name CHECKED, not the import name of NAME (never declared); with no name to
    # rename (`ren` empty: --auto found no entry, or each of its entries needs no replacement) the files stay
    # as they are, since an empty alternation matches '' (`--auto` with 0 entries would stop
    # here with KeyError '')
    word = re.compile(r"(?<![A-Za-z0-9_'])(%s)(?![A-Za-z0-9_'])" % '|'.join(re.escape(r) for r in sorted(ren, key=len, reverse=True)))
    for g in (sorted(os.listdir(out_dir)) if ren else []):
        if not g.endswith('.v') or g in gen_files:
            continue
        path = os.path.join(out_dir, g)
        old = open(path, encoding='utf-8').read()
        new = word.sub(lambda m: ren[m.group(1)], old)
        if new == old:
            continue
        k = len(word.findall(old))
        if check:
            print('%s: names %d replaced constants by their import name: DIFFERS from lerefl.py\'s output' % (g, k))
            bad += 1
        else:
            with open(path, 'w', encoding='utf-8') as out:
                out.write(new)
            print('%s: %d uses of the import names of the replaced constants renamed to their CHECKED' % (g, k))
    if auto:
        if '--pairs' in opts:
            with open(opts['--pairs'], 'w', encoding='utf-8') as out:
                out.write(''.join(x + '\n' for x in pairs))
        root_report(gen, auto, dict({n: c for n, _, c in withs}, **written), len(pairs))
    sys.exit(1 if bad else 3 if refused else 0)


if __name__ == '__main__':
    main()
