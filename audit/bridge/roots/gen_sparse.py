#!/usr/bin/env python3
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
"""gen_sparse.py NAME LEAN_NAME BITS SEL...: print the checked replacement (patch 0011) NAME of the
[_sparseCasesOn] definition LEAN_NAME over LeanCodegen.EmitC.Surface.CType, whose handlers are for
the constructors SEL (in the order of the handler arguments), with BITS (comma-separated) the bits
set in its mask (the indices of SEL).  The term is Lean's, with RootBits.hasNotBit_bn in place of
each else proof [Nat.ne_of_beq_eq_false rfl] (RootBits.v).  Then NAME_inst1, the replacement of
instance 1 (the motive in SProp, Lean's Prop; registered as lean.<LEAN_NAME>_inst1.checked, patch 0011),
which the plugin declares at the first use of that instance (Lean's proofs of
the _sparseCasesOn of CType.structuralEq at instance 1
time out at 30 s in every certify row); it is proved by cases on t, with the same else proofs: it is a
proof in SProp, so Rocq's kernel finds it convertible with Lean's term at that instance (whose
motive of the List field is PUnit at Prop, PUnit_inst1, imported with the definitional-UIP flag; the
replacement names no PUnit).

`gen_sparse.py eqs EXPORT OUTDIR [--declared FILE] [--list]`: the checked
replacements of the equations match_<n>.eq_<k> of every match compiled with _sparseCasesOn
(any inductive; main_eqs below), and of each function equation F.eq_k
whose matcher equation M.eq_k has a string-rule replacement there: M.eq_k's lemma after one delta step of
F (gen_feq below; primBase?.eq_1 .. eq_35, each over 1500 s in Fail mode with Lean's proof).

`gen_sparse.py poly EXPORT OUTDIR [--declared FILE] [--list]`: the replacements of
the first mode for every _sparseCasesOn over CType of EXPORT, their handlers and masks read from the
export (main_poly below)."""
import sys
# ---- the match equations of a sparse match ----
# gen_sparse.py eqs EXPORT OUTDIR [--declared FILE] [--list]: for every matcher M (a definition named ...match_<n>)
# of EXPORT (a lean4export 3.1.0 export) whose value names a _sparseCasesOn_<k>, and every theorem
# M.eq_<k> of EXPORT, write OUTDIR/<File>.v, the checked replacement (patches 0009/0011) of the
# equation at instance 0 and, under the instance-1 rule below, at instance 1 (the first universe
# parameter, the motive's universe, at Lean's Prop: SProp), and print its split.py argument
# NAME=<File>.v:<Lemma>.  The statement is the equation's type printed by l2r.py (the plugin's names),
# with each universe parameter as a Rocq universe of the same name (Type@{u_1}, and the explicit
# instance @{u_1} of every constant used at the parameters); the proof is the general one of a match
# equation: `intros`, then at instance 0, for an equation with overlap hypotheses (Lean's
# `x = p -> ... -> False` for every earlier alternative), `destruct` of each discriminant that the
# equation leaves a variable, and in each case either `LeanImport.Lean.eq_refl` (the matcher
# computes, through the checked _sparseCasesOn above) or the elimination of Lean's False from the
# overlap hypothesis whose patterns the case matches; at instance 1 both sides are proofs in SProp
# and LeanImport.Lean.eq_refl_inst1 proves it.  The import checks the type of each against the
# exported one (lean.ml declare_def; Lean's proof, whose else cases compute Nat.hasNotBit in the
# import's unary Nat, is not checked: CType.structuralEq.match_1.eq_20 takes 432.6 s alone).
# An equation the rule does not cover is refused with a line "refused: NAME: reason" on stderr and
# keeps Lean's proof (an equation over a constant with an algebraic universe, a pattern that is not a
# constructor applied to variables, an overlap hypothesis whose pattern has in a field a constant that is
# not a constructor without parameters or fields, a universe that is not a parameter, an expression that
# l2r.py does not print, such as a projection; a string literal is printed as the plugin's term of it,
# l2r.py); exit 0 unless EXPORT is
# unreadable.  --declared FILE: only the equations named in FILE (the names a row's delta declares; the
# others are in the step).
# The nested rule (for a one-level destruct's "No applicable tactic" and the 90 s timeout
# of Lean's own proof at sameImpureSurfaceType.match_1.eq_9): an overlap hypothesis whose pattern has a
# constructor without parameters or fields in a field (`.pointer .leanObject`; isCType's
# `.int .i8 .unsigned attr`) is a nested pattern; after the one-level `destruct`s each case tries the
# alternatives, then `match goal` picks a hypothesis of the inductive of such a constant (backtracking over
# them), destructs it and tries again, at most as many times as one hypothesis has such constants.
# The instance-1 rule: the lemma at instance 1 is written only when EXPORT uses the
# equation at instance 1 (a constant of EXPORT names it with a first universe that is 0, or a parameter,
# which an instance of the declaration using it may set to 0) and, with --declared, its matcher M is
# declared in FILE: the lemma's statement names M_inst1, which the plugin declares lazily, and split.py's
# upfront mechanism (Lean Upfront Instantiation around M's line) declares it before the Load only for a
# constant of this export (a matcher of the step is not: the Load would name an undeclared
# M_inst1, as Certify10_nine at dereferenceLocation.match_5.eq_2 does).  Otherwise that instance
# keeps Lean's proof; a line "instance 1 not written: NAME: reason" on stderr says so (not a refusal).
# --list prints the pairs without writing files.  The pairs are printed after
# "@alone=SparseMatchEqs.v" (a file with a comment only, written to OUTDIR): split.py loads no other file
# before them (box/run.sh prep-row appends them to roots_pairs's).
import os, re, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import l2r

class Refused(Exception):
    pass

# the expression kinds that l2r.P.pr prints (a projection: not printed; a string literal: printed)
PRINTED = ('bvar', 'sort', 'const', 'app', 'lam', 'forallE', 'letE', 'natVal', 'strVal', 'mdata')

class PolyP(l2r.P):
    """l2r.P at a universe instance: lmap maps each Lean universe parameter to "SProp" or to the name
    of a Rocq universe."""
    def __init__(self, names, levels, exprs, decls, lmap):
        super().__init__(names, levels, exprs, {})
        self.decls, self.lmap = decls, lmap
        self.poly = any(v != 'SProp' for v in lmap.values())
    def lv(self, k):
        # the Rocq universe of Lean level k: None (SProp), ("Set", n) or (u, n) for a parameter u
        l = self.levels[k]
        if l[0] == 'zero': return None
        if l[0] == 'param':
            v = self.lmap[l2r.lean_str(self.names[l[1]])]
            return None if v == 'SProp' else (v, 0)
        if l[0] == 'succ':
            u = self.lv(l[1])
            return ('Set', 1) if u is None else (u[0], u[1] + 1)
        a, b = self.lv(l[1]), self.lv(l[2])
        if b is None: return a if l[0] == 'max' else None
        if a is None or a == b: return b
        if a[0] == 'Set' and b[0] == 'Set': return ('Set', max(a[1], b[1]))
        # lean.ml simplify_universe: every parameter is above Set, so max(Set+n, u+m) is u+m for n <= m + 1
        if a[0] == 'Set' and a[1] <= b[1] + 1: return b
        if b[0] == 'Set' and b[1] <= a[1] + 1: return a
        raise Refused('the algebraic universe of level %d' % k)
    def zero(self, k):
        return self.lv(k) is None
    def pr(self, k, ctx):
        o = self.exprs[k]
        if not any(t in o for t in PRINTED):
            # (Certify10_nine's delta has a match equation with a string literal, which l2r.py
            # prints; a projection it does not) the equation is refused, so the import
            # checks Lean's own proof of it
            raise Refused('an expression that l2r.py does not print (%s)' % ', '.join(t for t in o if t != 'ie'))
        if 'sort' in o:
            u = self.lv(o['sort'])
            if u is None: return 'SProp'
            if u[0] == 'Set':
                if self.poly:
                    raise Refused('a sort at a concrete universe in a universe-polymorphic statement')
                return 'Type'
            return 'Type@{%s}' % (u[0] if u[1] == 0 else '%s+%d' % u)
        return super().pr(k, ctx)
    def const(self, c):
        us = [self.lv(l) for l in c['us']]
        base = super().const(c)
        poly = [u for u in us if u is not None and u[0] != 'Set']
        if not poly:
            return base
        if any(u is not None and (u[0] == 'Set' or u[1]) for u in us):
            raise Refused('%s at a universe that is not a parameter' % l2r.lean_str(self.names[c['name']]))
        if c['name'] in self.decls and algebraic(self, c['name'], sum(1 << j for j, u in enumerate(us) if u is None)):
            raise Refused('%s has algebraic universes' % l2r.lean_str(self.names[c['name']]))
        return '%s@{%s}' % (base, ' '.join(u[0] for u in us if u is not None))
    def fresh(self, n, ctx):
        comps = self.names.get(n, ['x']) or ['x']
        if '_@' in comps:
            comps = comps[:comps.index('_@')] or ['x']
        base = re.sub(r'[^A-Za-z0-9_\']', '_', 'v_' + l2r.rocq_name(comps))
        x, i = base, 0
        while x in ctx:
            i += 1
            x = '%s%d' % (base, i)
        return x

def lv_tree(p, k):
    """Lean level k as a tree over the names of the universe parameters."""
    l = p.levels[k]
    if l[0] == 'zero': return ('zero',)
    if l[0] == 'param': return ('param', l2r.lean_str(p.names[l[1]]))
    if l[0] == 'succ': return ('succ', lv_tree(p, l[1]))
    return (l[0], lv_tree(p, l[1]), lv_tree(p, l[2]))

def ev_tree(t, env):
    """PolyP.lv on a tree, env mapping each parameter to None (SProp) or a Rocq universe (u, n) / ("Set", n):
    None, ("Set", n) or (u, n); Refused for a universe that is not of that form (an algebraic one)."""
    if t[0] == 'zero': return None
    if t[0] == 'param': return env[t[1]]
    if t[0] == 'succ':
        u = ev_tree(t[1], env)
        return ('Set', 1) if u is None else (u[0], u[1] + 1)
    a, b = ev_tree(t[1], env), ev_tree(t[2], env)
    if b is None: return a if t[0] == 'max' else None
    if a is None or a == b: return b
    if a[0] == 'Set' and b[0] == 'Set': return ('Set', max(a[1], b[1]))
    # lean.ml simplify_universe: every parameter is above Set, so max(Set+n, u+m) is u+m for n <= m + 1
    if a[0] == 'Set' and a[1] <= b[1] + 1: return b
    if b[0] == 'Set' and b[1] <= a[1] + 1: return a
    raise Refused('an algebraic universe')

def subst_tree(t, sub):
    if t[0] == 'param': return sub[t[1]]
    if t[0] == 'zero': return t
    return (t[0],) + tuple(subst_tree(x, sub) for x in t[1:])

def is_level(v):
    """A universe of an instance that the plugin does not add as a universe of its own (lean.ml to_univ_level:
    a level, SProp, or Set+n)."""
    return v is None or v[0] == 'Set' or v[1] == 0

_alg_memo = {}
def alg_trees(p, cidx, inst):
    """The universes that the plugin adds to the Rocq instance of the constant cidx at instance inst, beyond
    its non-SProp parameters (lean.ml univ_entry_gen), as trees over cidx's parameters: each universe of a
    constant used in its type or value that is not a level, and each such universe of a constant it uses,
    with the use's universes substituted and simplified (lean.ml instantiate: `simplify_universe (subst
    alg)`, then to_univ_level; e.g. congrFun'.{u_1, 1} has the universe imax(u, v) of congrFun',
    which is max(u_1, Set+1) = u_1 there, a level)."""
    key = (cidx, inst)
    if key in _alg_memo: return _alg_memo[key]
    _alg_memo[key] = []
    kind, d = p.decls[cidx]
    ps = [l2r.lean_str(p.names[x]) for x in d.get('levelParams', [])]
    env = {u: (None if inst >> j & 1 else (u, 0)) for j, u in enumerate(ps)}
    out, seen, todo = [], set(), [d['type']] + ([d['value']] if 'value' in d else [])
    def check(t):
        try:
            if is_level(ev_tree(t, env)): return
        except Refused:
            pass
        out.append(t)
    while todo:
        e = todo.pop()
        if e in seen: continue
        seen.add(e)
        o = p.exprs[e]
        if 'const' in o:
            ts = [lv_tree(p, l) for l in o['const']['us']]
            vals = []
            for t in ts:
                try:
                    vals.append(ev_tree(t, env))
                except Refused:
                    vals.append('alg')
            for t, v in zip(ts, vals):
                if v == 'alg' or not is_level(v):
                    out.append(t)
            c = o['const']['name']
            if c in p.decls and ts:
                cps = [l2r.lean_str(p.names[x]) for x in p.decls[c][1].get('levelParams', [])]
                if len(cps) == len(ts):
                    sub = dict(zip(cps, ts))
                    for a in alg_trees(p, c, sum(1 << j for j, v in enumerate(vals) if v is None)):
                        check(subst_tree(a, sub))
        for kk in ('app', 'lam', 'forallE', 'letE', 'mdata', 'proj'):
            if kk in o:
                for f, v in o[kk].items():
                    if f in ('fn', 'arg', 'type', 'body', 'value', 'expr', 'struct') and isinstance(v, int):
                        todo.append(v)
    _alg_memo[key] = out
    return out

def algebraic(p, cidx, inst):
    """Whether the plugin gives the constant cidx at instance inst universes of its own beyond its non-SProp
    parameters (alg_trees), so that its Rocq instance has more universes than those."""
    return bool(alg_trees(p, cidx, inst))

def ind_in_prop(p, ind):
    """Whether the inductive ind (a name index) lands in Prop (Lean's Sort 0: SProp in the import)."""
    e = p.decls[ind][1]['type']
    while 'forallE' in p.exprs[e]:
        e = p.exprs[e]['forallE']['body']
    o = p.exprs[e]
    return 'sort' in o and l2r.is_zero(p.levels, o['sort'])

def field_alias(p, d, args, i):
    """The abbreviation rule (S110: the Except.ok field of parameterReady.match_3 is declared
    with the parameter alpha, which the pattern sets to Direct.SExpr, a def whose value is Surface.Expr; after
    the one-level destructs the hypothesis has type SExpr, which a `match goal` pattern on Surface.Expr does not
    match, "No applicable tactic"): the `match goal` pattern of the type of field i of the constructor d applied
    to args when that type's head, after the constructor's own parameters are replaced by args, is a def
    (`@A _ .. _`), else None."""
    e, bs = d['type'], []
    while 'forallE' in p.exprs[e] and len(bs) <= d['numParams'] + i:
        bs.append(p.exprs[e]['forallE'])
        e = bs[-1]['body']
    if len(bs) <= d['numParams'] + i:
        return None
    h, hargs = app_spine(p, bs[d['numParams'] + i]['type'])
    if 'bvar' in p.exprs[h]:
        j = d['numParams'] + i - 1 - p.exprs[h]['bvar']
        if not 0 <= j < d['numParams']:
            return None
        h, pargs = app_spine(p, args[j])
        hargs = pargs + hargs
    o = p.exprs[h]
    if 'const' not in o or p.decls.get(o['const']['name'], (None,))[0] != 'def':
        return None
    name = l2r.P.const(p, {'name': o['const']['name'], 'us': o['const']['us']})
    return '@%s%s' % (name, ' _' * len(hargs)) if hargs else name

def nested_nodes(p, e, types, top=False, lits=None, alias=None):
    """The nested rule: the number of constructors below the top of the overlap pattern e (a variable, a
    proof, or a constructor applied to its parameters, any terms, and to fields that are again such
    patterns); the hypothesis type of each one's inductive (`@I _ .. _`, parameters and indices left to
    unification) is added to types, and so is alias, the field type of e when it is a def (field_alias).
    Anything else (a literal, a function application) is refused."""
    o = p.exprs[e]
    if 'bvar' in o:
        return 0
    if 'strVal' in o and lits is not None:
        # the string-overlap rule: a literal leaf, decided by string_overlap_proof
        lits.append(o['strVal'])
        return 0
    f, args = app_spine(p, e)
    fo = p.exprs[f]
    kind, d = p.decls.get(fo['const']['name'], (None, {})) if 'const' in fo else (None, {})
    if kind != 'ind' or 'numFields' not in d or len(args) != d['numParams'] + d['numFields']:
        raise Refused('an overlap hypothesis with a nested pattern that is not a constructor pattern')
    if ind_in_prop(p, d['induct']):
        return 0
    n = 0
    if not top:
        kd = p.decls[d['induct']][1]
        nu = kd['numParams'] + kd.get('numIndices', 0)
        # the base name (l2r.P.const): a pattern of `match goal` ignores universe instances
        name = l2r.P.const(p, {'name': d['induct'], 'us': fo['const']['us']})
        types.add('@%s%s' % (name, ' _' * nu) if nu else name)
        if alias is not None:
            types.add(alias)
        n = 1
    for i, a in enumerate(args[d['numParams']:]):
        n += nested_nodes(p, a, types, lits=lits, alias=field_alias(p, d, args, i))
    return n

def eq_parts(p, ty):
    """The binders of an equation's type and its conclusion's application (function, arguments)."""
    binders, e = [], ty
    while 'forallE' in p.exprs[e]:
        f = p.exprs[e]['forallE']
        binders.append(f)
        e = f['body']
    return binders, e

def app_spine(p, e):
    args = []
    while 'app' in p.exprs[e]:
        args.append(p.exprs[e]['app']['arg'])
        e = p.exprs[e]['app']['fn']
    return e, args[::-1]

def const_name(p, e):
    o = p.exprs[e]
    return l2r.lean_str(p.names[o['const']['name']]) if 'const' in o else None

def flat_pattern(p, e, depth, const_fields=False):
    # a bound variable, or a constructor applied to its parameters (bound variables or constants) and
    # to bound variables for its fields (depth: binders in scope; const_fields: a constant is also
    # accepted in a field, for a discriminant of the left side, and in an overlap hypothesis's pattern
    # under the nested rule: the pattern `pointer leanObject` of
    # LeanCodegen.EmitC.Readiness.sameImpureSurfaceType.match_1.eq_9, whose one-level `destruct` left
    # the cases `pointer t` open at both rows: "No applicable tactic")
    o = p.exprs[e]
    if 'bvar' in o: return True
    f, args = app_spine(p, e)
    if 'const' not in p.exprs[f]: return False
    kind, d = p.decls.get(p.exprs[f]['const']['name'], (None, {}))
    if kind != 'ind' or 'numFields' not in d: return False
    np = d['numParams']
    return all('bvar' in p.exprs[a] or 'const' in p.exprs[a] for a in args[:np]) and \
        all('bvar' in p.exprs[a] or const_fields and 'const' in p.exprs[a] for a in args[np:])

def camel(s):
    s = re.sub(r'[^A-Za-z0-9]+', ' ', s)
    return ''.join(w[:1].upper() + w[1:] for w in s.split())

def eq_file(p, ename, k):
    comps = [c for c in p.names[ename] if not isinstance(c, tuple)][:-1]
    # the function of the match (the component before match_<n>), its namespace's last component, the match
    i = max(j for j, c in enumerate(comps) if re.fullmatch(r'match_\d+', c))
    fn = comps[i - 1] if i >= 1 else 'Match'
    ns = comps[i - 2] if i >= 2 else ''
    return '%s%s%sEq%s' % (camel(ns), camel(fn), camel(comps[i]), k)

def statement(p, d, binders):
    ctx, parts = [], []
    for f in binders:
        x = p.fresh(f['name'], ctx)
        parts.append('(%s : %s)' % (x, p.pr(f['type'], ctx)))
        ctx.append(x)
    return ctx, parts

def maybe_zero(levels, k):
    # whether level k is 0 at some instance of the declaration that it is in (a parameter may be set to 0)
    l = levels[k]
    if l[0] in ('zero', 'param'): return True
    if l[0] == 'succ': return False
    if l[0] == 'max': return maybe_zero(levels, l[1]) and maybe_zero(levels, l[2])
    if l[0] == 'imax': return maybe_zero(levels, l[2])
    return True

def surely_zero(levels, k):
    # whether level k is 0 at every instance
    l = levels[k]
    if l[0] == 'zero': return True
    if l[0] in ('succ', 'param'): return False
    if l[0] == 'max': return surely_zero(levels, l[1]) and surely_zero(levels, l[2])
    if l[0] == 'imax': return surely_zero(levels, l[2])
    return False

def used_at_inst1(levels, exprs, want):
    # the constants of want (name indices) that a constant of the export names at instance 1 (or may: a
    # parameter as the first universe), the instance-1 rule's first condition
    at1 = set()
    for o in exprs.values():
        c = o.get('const')
        if c and c['name'] in want and c['us'] and maybe_zero(levels, c['us'][0]) \
                and not any(surely_zero(levels, l) for l in c['us'][1:]):
            at1.add(c['name'])
    return at1

def inst_names(text):
    # the names C_inst<i> (C_inst<i>_recl, C_inst<i>_indl: a recursor) of the plugin in text, without Lean.v's
    return {m.group(1) for m in re.finditer(r"(?<![\w'.])([A-Za-z0-9_']+_inst\d+)(?:_recl|_indl)?(?![\w'])", text)}

# The string rule: a match on string literals (Lean 4.35 compiles
# `| .name "obj" => ..` to `dite (s = "obj") (instDecidableEqString s "obj") ..`) checks each literal with
# String.decEq, which Rocq computes over the UTF-8 bytes of `String.ofList [Char.ofNat n, ..]`: measured,
# `Eval lazy in Decidable_decide (instDecidableEqString OBJ OBJ)` ("obj" twice) did not
# finish in 120 s, `vm_compute` neither, the unification of that decide with `true` not in 300 s, and
# `Eval lazy in Char_ofNat 111%Nat` stops with a stack overflow after 9.8 s (the Fin of its UInt32 is
# bounded by UInt32_size = 0x100000000, a binary N that reduces to a unary Nat); the decision of two
# literals that differ in their first byte took 0.048 s.  So the proof never computes a decision: it
# destructs every decision `instDecidableEqString s L` of a literal D of the left side against a literal L
# of the match (Lean 4.35's Decidable is the structure `Decidable.intro (decide : Bool) (h : Bool.Reflects
# decide p)`), and closes the case that contradicts it: D = L, decide = false: `h eq_refl`; D <> L,
# decide = true: the disequality of the first UTF-8 byte in which D and L differ (or the end of the
# shorter), computed only on that byte.  The variable rule: every step whose
# conversion Rocq's kernel checks at a decision of D runs at a variable s in place of the literal D (the
# kernel's conversion of the unfolded match against the goal, and each destruct): the proof first proves
# the equation from its form at every s with e : D = s (the right side transported along e), and only
# the closing steps substitute D for s (`destruct e`), where every decision is a constructor.  With the
# literal itself in those steps, the kernel would compute String.decEq D L at Qed, and its decide of "obj"
# against "obj" alone does not finish in 60 s; with this rule such a Qed takes a fraction of a second.
STRING_TEST = 'instDecidableEqString'
STRING_KEEP = ('dite', 'instDecidableEqString', 'String.ofList', 'Char.ofNat', 'Eq.ndrec_symm')

# The long-chain form of the string rule: when
# string_proof destructs at least LONG decisions (primBase?.match_1.eq_1..35 of LeanCodegen/Source/Readback.lean:
# 31 to 44; every other string root of check_sound's closure at most 8), `lazy -[..]` alone passed 7 GB in 143 s in eq_1,
# so the proof (1) reduces with `lazy beta iota zeta delta [..]` of only the
# matcher and the matchers, casesOn and recursors its value runs (string_unfolds); (2) sets each decision literal
# (litK), then every other String.ofList literal and every closed Nat.ne_of_beq_eq_false proof of the goal, so
# each case step types a small goal (eq_1: 31 decisions in 24.865 s, at most 1.285 s each;
# 157.762 s with the literals in the goal); (3) decides by `case (dec s
# litK); intros b; case b; intros h`; (4) unfolds the set definitions (`subst`) before the closing destructs
# of the str_e<i> (without it `destruct str_e2` stopped: "Tried to normalize ill-typed term").  The
# statement is unchanged; the kernel checks the proof at Qed.  Error Mode Skip calibration over CertBox.S002:
# eq_1..eq_3 as this file writes them from run-b1480fa76's export load in 91.292,
# 77.02 and 87.554 s, each "is replaced by ... (type and body convertible at 1 universe level)", 0 lines skipped.
# Every other root of that export (109 of 144) is written byte for byte as before.
LONG = 16

# the Lean constants that a matcher's value runs when the matcher is applied to constructors: other matchers,
# casesOn and _sparseCasesOn (definitions), and the recursors (string_unfolds)
UNFOLDS = re.compile(r'\.(match_\d+|_sparseCasesOn_\d+|casesOn)$')

def string_unfolds(p, mc):
    """The Rocq names of the string rule's reduction (`lazy beta iota zeta delta [..]`): the matcher M (mc:
    its constant at the left side) and, from M's value on, every definition named *.match_<n>,
    *._sparseCasesOn_<n> or *.casesOn and every recursor that such a value names outside the types of its
    binders, each at the instance of its occurrence (the plugin's name for it, without a universe
    instance), its value read again at that instance.  Refused: the constructors of String's
    representation (STRING_CTORS: String.ofByteArray, ByteArray.mk, Array.mk, UInt8.ofBitVec,
    BitVec.ofFin, List) that string_diseq names are not declared."""
    idx = {l2r.lean_str(v): k for k, v in p.names.items() if v and l2r.lean_str(v) in STRING_CTORS}
    miss = [c for c in STRING_CTORS if c not in idx or idx[c] not in p.decls]
    if miss:
        raise Refused('a match on string literals whose export does not declare %s' % ', '.join(miss))
    out, todo = set(), [(p, mc)]
    while todo:
        q, c = todo.pop()
        rn = l2r.P.const(q, c)
        if rn in out: continue
        out.add(rn)
        kind, d = p.decls.get(c['name'], (None, {}))
        if kind != 'def' or 'value' not in d: continue
        lm = {l2r.lean_str(p.names[u]): ('SProp' if q.zero(l) else l2r.lean_str(p.names[u]))
              for u, l in zip(d.get('levelParams', []), c['us'])}
        cq = PolyP(p.names, p.levels, p.exprs, p.decls, lm)
        seen, stack = set(), [d['value']]
        while stack:
            k = stack.pop()
            if k in seen: continue
            seen.add(k)
            o = p.exprs[k]
            if 'const' in o:
                n2 = l2r.lean_str(p.names[o['const']['name']])
                k2 = p.decls.get(o['const']['name'], (None, {}))[0]
                if (k2 == 'def' and UNFOLDS.search(n2)) or (k2 == 'ind' and n2.endswith('.rec')):
                    todo.append((cq, o['const']))
            if 'app' in o: stack += [o['app']['fn'], o['app']['arg']]
            if 'lam' in o: stack.append(o['lam']['body'])
            if 'letE' in o: stack += [o['letE']['value'], o['letE']['body']]
            if 'mdata' in o: stack.append(o['mdata']['expr'])
            if 'proj' in o: stack.append(o['proj']['struct'])
    return sorted(out)


# The decisions of string equality: a match on string literals tests each literal with
# the DecidableEq String instance in scope where it is elaborated, instDecidableEqString or another
# constant of type `DecidableEq String` (LeanCodegen/Source/Readback.lean makes LeanCodegen.EmitC.Utf8.decEq,
# the byte comparison, a local instance: primBase?.match_1 tests its literals with it).  Every rule below
# names a decision by its constant, so it accepts every constant of that type (each is a Decidable (s = L)
# that the proof destructs, never computes), recognised by its type in the export, not by its name.
def string_tests(p):
    if not hasattr(p, '_string_tests'):
        t = {STRING_TEST}
        for k, (kind, d) in p.decls.items():
            if kind == 'def' and 'type' in d:
                f, args = app_spine(p, d['type'])
                if const_name(p, f) == 'DecidableEq' and len(args) == 1 and const_name(p, args[0]) == 'String':
                    t.add(l2r.lean_str(p.names[k]))
        p._string_tests = t
    return p._string_tests

def string_decision(p, value):
    """The Rocq name of the one decision constant of string equality that the match tests its literals
    with (Refused if it tests them with two)."""
    ts, seen, stack, found = string_tests(p), set(), [value], {}
    while stack:
        k = stack.pop()
        if k in seen: continue
        seen.add(k)
        o = p.exprs[k]
        if 'app' in o:
            f, args = app_spine(p, k)
            if const_name(p, f) in ts and len(args) == 2 and 'strVal' in p.exprs[args[1]]:
                found[const_name(p, f)] = l2r.P.const(p, p.exprs[f]['const'])
        for kk in ('app', 'lam', 'forallE', 'letE', 'mdata'):
            if kk in o:
                for f2, v in o[kk].items():
                    if f2 in ('fn', 'arg', 'type', 'body', 'value', 'expr') and isinstance(v, int):
                        stack.append(v)
    if len(found) != 1:
        raise Refused('a match on string literals with %d decisions of string equality (%s)'
                      % (len(found), ', '.join(sorted(found))))
    return list(found.values())[0]
STRING_CTORS = ('String.ofByteArray', 'ByteArray.mk', 'Array.mk', 'UInt8.ofBitVec', 'BitVec.ofFin', 'List.cons',
                'List.nil')

def string_literals(p, e, out, seen, tests=False):
    """The string literals in e, in order, each once (tests: only the second argument of a decision
    `instDecidableEqString _ L`)."""
    stack = [e]
    while stack:
        k = stack.pop()
        if k in seen: continue
        seen.add(k)
        o = p.exprs[k]
        if 'strVal' in o and not tests and o['strVal'] not in out:
            out.append(o['strVal'])
        if tests and 'app' in o:
            f, args = app_spine(p, k)
            if const_name(p, f) in string_tests(p) and len(args) == 2 and 'strVal' in p.exprs[args[1]] \
                    and p.exprs[args[1]]['strVal'] not in out:
                out.append(p.exprs[args[1]]['strVal'])
        for kk in ('app', 'lam', 'forallE', 'letE', 'mdata'):
            if kk in o:
                for f2, v in o[kk].items():
                    if f2 in ('fn', 'arg', 'type', 'body', 'value', 'expr') and isinstance(v, int):
                        stack.append(v)
    return out

def string_chains(p, value):
    """The literals L of the decisions `instDecidableEqString _ L` of the match, in chains: Lean compiles
    the alternatives on one string discriminant to a dite on the decision of the first literal whose
    else branch holds the dite of the next one; a decision met elsewhere (a then branch, a handler)
    starts a chain of its own.  Each chain in the order the match tests its literals."""
    chains, stack, seen = [], [(value, None)], set()
    while stack:
        k, ch = stack.pop()
        if ch is None:
            if k in seen: continue
            seen.add(k)
        o = p.exprs[k]
        if 'lam' in o or 'mdata' in o:
            stack.append((o['lam']['body'] if 'lam' in o else o['mdata']['expr'], ch))
            if 'lam' in o:
                stack.append((o['lam']['type'], None))
            continue
        f, args = app_spine(p, k)
        if const_name(p, f) == 'dite' and len(args) == 5:
            hf, ha = app_spine(p, args[2])
            if const_name(p, hf) in string_tests(p) and len(ha) == 2 and 'strVal' in p.exprs[ha[1]]:
                if ch is None:
                    ch = []
                    chains.append(ch)
                if p.exprs[ha[1]]['strVal'] not in ch:
                    ch.append(p.exprs[ha[1]]['strVal'])
                stack.extend([(args[0], None), (args[1], None), (args[4], ch), (args[3], None)])
                continue
        for kk in ('app', 'lam', 'forallE', 'letE', 'mdata'):
            if kk in o:
                for f2, v in o[kk].items():
                    if f2 in ('fn', 'arg', 'type', 'body', 'value', 'expr') and isinstance(v, int):
                        stack.append((v, None))
    return chains

def string_names(p, value):
    """The Rocq names that the string rule's proof names, or Refused: the constructors of String's
    representation (String.ofByteArray, ByteArray.mk, Array.mk, UInt8.ofBitVec, BitVec.ofFin, List) and
    the constants of the match that `lazy` leaves folded."""
    idx = {l2r.lean_str(v): k for k, v in p.names.items() if v and l2r.lean_str(v) in STRING_CTORS + STRING_KEEP}
    miss = [c for c in STRING_CTORS if c not in idx or idx[c] not in p.decls]
    if miss:
        raise Refused('a match on string literals whose export does not declare %s' % ', '.join(miss))
    keep, seen, stack = set(), set(), [value]
    while stack:
        k = stack.pop()
        if k in seen: continue
        seen.add(k)
        o = p.exprs[k]
        if 'const' in o and (l2r.lean_str(p.names[o['const']['name']]) in STRING_KEEP
                             or l2r.lean_str(p.names[o['const']['name']]) in string_tests(p)):
            keep.add(l2r.P.const(p, o['const']))
        if 'strVal' in o:
            keep.update(('String_ofList', 'Char_ofNat'))
        for kk in ('app', 'lam', 'forallE', 'letE', 'mdata'):
            if kk in o:
                for f2, v in o[kk].items():
                    if f2 in ('fn', 'arg', 'type', 'body', 'value', 'expr') and isinstance(v, int):
                        stack.append(v)
    return sorted(keep)

def string_diseq(D, L, h, np):
    """A term of LeanImport.Lean.sEmpty from h : D = L (two different literals): the match on h with the
    return type F y, where F D is `0 = 0` and F L is sEmpty, F reading only the first UTF-8 byte in which
    they differ (or the end of the shorter one).  np: the number of parameters of each constructor of
    STRING_CTORS (a pattern names the import's parameters as `_`; otherwise "The constructor
    Array_mk_inst1 (in type Array_inst1) is expected to be applied to 2 arguments")."""
    def c(n, rocq):
        return rocq + ' _' * np[n]
    bd, bl = D.encode('utf-8'), L.encode('utf-8')
    i = 0
    while i < len(bd) and i < len(bl) and bd[i] == bl[i]:
        i += 1
    assert bd != bl
    T, E = '(LeanImport.Lean.eq LeanImport.Lean.Nat_zero LeanImport.Lean.Nat_zero)', 'LeanImport.Lean.sEmpty'
    eqn = ('(fix eqn (n : LeanImport.Lean.Nat) (m : Datatypes.nat) {struct m} : SProp := match n, m with '
           '| LeanImport.Lean.Nat_zero, Datatypes.O => %s | LeanImport.Lean.Nat_succ n0, Datatypes.S m0 => eqn n0 m0 '
           '| _, _ => %s end)' % (T, E))
    if i < len(bd):
        cons = ('match b with %s bv => match bv with %s f => %s f.(LeanImport.Lean.val _) %d%%nat '
                'end end' % (c('UInt8.ofBitVec', 'UInt8_ofBitVec'), c('BitVec.ofFin', 'BitVec_ofFin'), eqn, bd[i]))
        nil = E
    else:
        cons, nil = E, T
    cn, nl = c('List.cons', 'List_cons_inst1'), c('List.nil', 'List_nil_inst1')
    g = 'match l%d with %s b _ => %s | %s => %s end' % (i, cn, cons, nl, nil)
    for j in reversed(range(i)):
        g = 'match l%d with %s _ l%d => %s | %s => %s end' % (j, cn, j + 1, g, nl, E)
    F = ('match y with %s ba _ => match ba with %s arr => match arr with '
         '%s l0 => %s end end end' % (c('String.ofByteArray', 'String_ofByteArray'), c('ByteArray.mk', 'ByteArray_mk'),
                                      c('Array.mk', 'Array_mk_inst1'), g))
    return ('(match (%s : LeanImport.Lean.eq %s %s) in @LeanImport.Lean.eq _ _ y return %s with '
            'LeanImport.Lean.eq_refl _ => LeanImport.Lean.eq_refl LeanImport.Lean.Nat_zero end)'
            % (h, l2r.string_lit(D), l2r.string_lit(L), F))

def string_proof(p, value, discr, refl, mc=None):
    """The string rule's proof lines (None: the left side has no literal, or the match tests none).
    The decisions destructed are those the match meets at the left side: for each literal D of it and
    each chain of string_chains, the chain's decisions of D in order up to the first literal equal to D
    (the dite of that one takes its then branch, so the match tests no later literal of the chain).
    The variable rule: for each literal D, in order, the goal `A = l = r` (A, l over D) is
    proved by `H D eq_refl` from H : forall s (e : D = s), l[s] = (r transported along e to A[s]) (the
    abstraction of D in A and in l is Rocq's `pattern`); the proof then runs `lazy` and the destructs at
    the variables str_s<i>; a case that contradicts D = L or D <> L gets its proof of D = L from e, and
    the last case substitutes D for each variable (`destruct str_e<i>`) before eq_refl closes it."""
    chains = string_chains(p, value)
    Ds = []
    for a in discr:
        string_literals(p, a, Ds, set())
    if not chains or not Ds:
        return None
    pairs = []
    for D in Ds:
        for ch in chains:
            for L in ch:
                if (D, L) not in pairs:
                    pairs.append((D, L))
                if L == D:
                    break
    keep = string_names(p, value)
    sdec = string_decision(p, value)
    idx = {l2r.lean_str(v): k for k, v in p.names.items() if v and l2r.lean_str(v) in STRING_CTORS}
    np = {c: p.decls[idx[c]][1]['numParams'] for c in STRING_CTORS}
    sv = {D: i for i, D in enumerate(Ds, 1)}
    out = ['Proof.', '  intros.']
    for D in Ds:
        lit = l2r.string_lit(D)
        out.append('  lazymatch goal with |- @LeanImport.Lean.eq ?A ?l ?r =>')
        out.append('    lazymatch eval pattern %s in A with ?F _ => lazymatch eval pattern %s in l with ?G _ =>'
                   % (lit, lit))
        out.append('      refine ((fun H : forall s (e : LeanImport.Lean.eq %s s), LeanImport.Lean.eq (G s)' % lit)
        out.append('          (match e in @LeanImport.Lean.eq _ _ y return F y with LeanImport.Lean.eq_refl _ => r end)'
                   ' =>')
        out.append('        H %s (LeanImport.Lean.eq_refl _)) _) end end end.' % lit)
        out.append('  intros str_s%d str_e%d.' % (sv[D], sv[D]))
    long = mc is not None and len(pairs) >= LONG
    if long:
        lits = []
        for D, L in pairs:
            if L not in lits:
                lits.append(L)
        name = {L: 'lit%d' % (n + 1) for n, L in enumerate(lits)}
        out.append('  lazy beta iota zeta delta [%s].' % ' '.join(string_unfolds(p, mc)))
        out += ['  set (%s := %s).' % (name[L], l2r.string_lit(L)) for L in lits]
        out.append('  do 80 try (match goal with |- context [@String_ofList ?l] => let x := fresh "olit" in '
                   'set (x := @String_ofList l) end).')
        out.append('  do 80 try (match goal with |- context [@Nat_ne_of_beq_eq_false ?a ?b ?c] => '
                   'let x := fresh "ne" in set (x := @Nat_ne_of_beq_eq_false a b c) end).')
    else:
        out.append('  lazy -[%s].' % ' '.join(keep))
    for k, (D, L) in enumerate(pairs, 1):
        b, h = 'b%d' % k, 'hb%d' % k
        s, e, lit = 'str_s%d' % sv[D], 'str_e%d' % sv[D], l2r.string_lit(L)
        if long:
            out.append('  case (%s %s %s); intros %s; case %s; intros %s;' % (sdec, s, name[L], b, b, h))
        else:
            out.append('  destruct (%s %s %s) as [%s %s]; destruct %s;' % (sdec, s, lit, b, h, b))
        if D == L:
            out.append('    [ case (%s (match %s in @LeanImport.Lean.eq _ _ y return LeanImport.Lean.eq y %s with '
                       'LeanImport.Lean.eq_refl _ => LeanImport.Lean.eq_refl _ end)) | idtac ].' % (h, e, lit))
        else:
            hD = ('(match %s in @LeanImport.Lean.eq _ _ y return LeanImport.Lean.eq y %s -> LeanImport.Lean.eq %s %s '
                  'with LeanImport.Lean.eq_refl _ => fun h => h end %s)' % (e, lit, l2r.string_lit(D), lit, h))
            out.append('    [ idtac | case %s ].' % string_diseq(D, L, hD, np))
    if long:
        out.append('  repeat match goal with x := _ |- _ => subst x end.')
    out.append('  %s.' % '; '.join('destruct str_e%d' % sv[D] for D in reversed(Ds)))
    out.append('  exact (%s _).' % refl)
    out.append('Qed.')
    return out

def ov_tree(p, e):
    """An overlap pattern as a tree: ('var',) for a variable or a proof (a constructor of an inductive in
    Prop), ('lit', S) for a string literal, ('ctor', ctor, induct, [field trees]) for a constructor applied
    to its parameters and fields; Refused otherwise."""
    o = p.exprs[e]
    if 'bvar' in o: return ('var',)
    if 'strVal' in o: return ('lit', o['strVal'])
    f, args = app_spine(p, e)
    fo = p.exprs[f]
    kind, d = p.decls.get(fo['const']['name'], (None, {})) if 'const' in fo else (None, {})
    if kind != 'ind' or 'numFields' not in d or len(args) != d['numParams'] + d['numFields']:
        raise Refused('an overlap hypothesis with a pattern that is not a constructor pattern or a string literal')
    if ind_in_prop(p, d['induct']): return ('var',)
    return ('ctor', fo['const']['name'], d['induct'], [ov_tree(p, a) for a in args[d['numParams']:]])

# the size limit of a string-overlap proof (gen_eq)
SOP_MAX = 1000000

def string_overlap_proof(p, value, ctx, nb, binders, discr, hyps, nd, refl, mc=None):
    """The string-overlap rule: an equation with overlap hypotheses
    in a match that tests string literals (isObjectType.match_1.eq_6: `x = .const (.str .anonymous "obj")
    [] -> False`, ..), every discriminant of its left side a variable.  The proof is a case tree fixed
    at generation time from the overlap patterns (ov_tree), so that no tactic tries a step that can fail
    (a failed unification of two different literals unfolds Char.ofNat).  It tests the
    columns in the order of Lean's match compiler: at the first variable at which a
    hypothesis that the case can still match has a pattern, either `destruct v as [..]` (a constructor
    pattern; the fields become the first columns), or (a string literal pattern) `lazy` (dite, the
    decisions and the literals left folded) and the decisions `instDecidableEqString s L` of the
    column's literals, in the order of the hypotheses, each destructed: decide = false, the next
    literal (the hypotheses with the pattern L dropped); decide = true, s is replaced by L (`destruct`
    of L = s, built from the decision's proof, after reverting what names s; the hypotheses with
    another literal at s dropped); after the last literal's false case, the hypotheses with a variable
    at s.  A column with both a constructor and a literal pattern is refused.  A case that a pattern
    matches is closed by that overlap hypothesis (`case (H _ .. (refl _))`), any other by `refl` (the
    match computes the equation's alternative).  No decision is computed.  (The order every
    constructor first and then the literals of every compatible pattern, gives the same proof where no
    column is reordered, and otherwise a product of the decisions: primBase?.match_1.eq_36 at
    check_sound's closure, 15260051 characters, is 155161 in column order.)  With at least LONG overlap
    hypotheses each `lazy` is the weak head normal form of the left side only, also before
    every decision and no step before a `case` leaf (LZ below)."""
    keep = string_names(p, value)
    sdec = string_decision(p, value)
    dv = []
    for a in discr:
        if 'bvar' not in p.exprs[a]:
            raise Refused('an overlap hypothesis in a match on string literals whose left side has a pattern')
        dv.append(ctx[nb - 1 - p.exprs[a]['bvar']])
    # each hypothesis: (name, the number of its pattern variables, the tree of each discriminant)
    # (the short-overlap rule: a hypothesis with k < nd equations has the tree of a variable at
    # each discriminant that it does not equate, and its case takes k eq_refl)
    hs, neqs = [], {}
    for j, nv, k in hyps:
        hb = eq_parts(p, binders[j]['type'])[0]
        ts = [('var',)] * nd
        for i in range(len(hb) - k, len(hb)):
            _, eargs = app_spine(p, hb[i]['type'])
            b = p.exprs[eargs[1]].get('bvar')
            v = ctx[j - 1 - (b - i)] if b is not None and b >= i else None
            q = i - (len(hb) - nd) if k == nd else (dv.index(v) if v in dv else None)
            if v is None or q is None or v != dv[q] or (k < nd and ts[q] != ('var',)):
                raise Refused('an overlap hypothesis in a match on string literals that is not on the discriminants')
            ts[q] = ov_tree(p, eargs[2])
        hs.append((ctx[j], nv, ts))
        neqs[ctx[j]] = k
    nvars = {h: nv for h, nv, _ in hs}
    order = [h for h, _, _ in hs]
    cnt = [0]
    def fresh(pre):
        while True:
            cnt[0] += 1
            w = '%s%d' % (pre, cnt[0])
            if w not in ctx: return w
    # the long overlap tree (link 3): with at least LONG overlap hypotheses (only
    # primBase?.match_1.eq_36 in check_sound's closure: 35 of them) no step of the tree normalizes the goal.
    # `lazy -[keep]` is a strong normalization: it also reduces under the binders and in every branch of the
    # unfolded matcher and its _sparseCasesOn, whose else-continuations the match compiler duplicates (a full
    # normalization is killed at 46.2 GB in eq_36's Load; run one at a time, its first 7 steps take
    # <= 0.6 s each and the 8th, at the case `.str (.str .anonymous s) t`, alone grows from 6.8 to 30.2 GB in
    # 15 min; string_proof's `lazy beta iota zeta delta [string_unfolds]` also grows to 40 GB in 30 min).  Here
    # each step puts only the left side in weak head normal form, which is as far as the next decision or leaf
    # needs (`lazy head` with all flags, the kept names minus dite, so that it goes through the dite to the
    # decision), by change_no_check: no cast, the kernel checks every such conversion at Qed (no new trust);
    # and no step before a `case (H ..)` leaf, whose unification needs none (eq_36 compiles
    # in 416 s, tree 349 s, Qed 36 s, MAXRSS 10.8 GB).  `lazy head -[..]` would be a syntax error: Rocq 9.2's
    # strategy_flag takes a lone `head` as the red_flag list
    WH = mc is not None and len(hyps) >= LONG
    if WH:
        LZ = ("match goal with |- ?E ?a ?b => let a' := eval lazy head beta iota zeta delta -[%s] in a in "
              "change_no_check (E a' b) end" % ' '.join(k for k in keep if k != 'dite'))
    else:
        LZ = 'lazy -[%s]' % ' '.join(keep)
    def close(alive):
        hit = [h for h in order if h in alive]
        if hit:
            return 'case (%s%s%s)' % (hit[0], ' _' * nvars[hit[0]], ' (%s _)' % refl * neqs[hit[0]])
        return 'exact (%s _)' % refl
    def keep_only(vs, keep):
        return [(w, {h: t for h, t in sub.items() if h in keep}) for w, sub in vs]
    def tree(vs, alive, lazied, hks):
        # vs: [(variable, {hypothesis: subtree})], in Lean's column order; alive: the hypotheses whose
        # patterns this case can still match, the keys of each sub (column order); hks: the
        # decision proofs so far of each string variable (reverted with it)
        pre = LZ + '; ' if WH or not lazied else ''
        for k, (v, sub) in enumerate(vs):
            # the first column that a pattern of a live hypothesis fixes, as Lean's match compiler tests the
            # first column (casesOn, the fields becoming the first columns; or the literals of a column, in
            # the order of the alternatives, each decision's false case keeping the other alternatives)
            cs = [sub[h] for h in order if h in sub and sub[h][0] == 'ctor']
            Ls = []
            for h in order:
                if h in sub and sub[h][0] == 'lit' and sub[h][1] not in Ls:
                    Ls.append(sub[h][1])
            if cs and Ls:
                raise Refused('an overlap column with both a constructor and a string literal pattern')
            if cs:
                ind = cs[0][2]
                pats, brs = [], []
                for c in p.decls[ind][1]['ctors']:
                    nf = p.decls[c][1]['numFields']
                    fs = [fresh('w') for _ in range(nf)]
                    pats.append(' '.join(fs))
                    al = {h for h in alive if sub[h][0] != 'ctor' or sub[h][1] == c}
                    fields = [(fs[i], {h: (sub[h][3][i] if sub[h][0] == 'ctor' else ('var',))
                                       for h in order if h in al}) for i in range(nf)]
                    nvs = keep_only(vs[:k], al) + fields + keep_only(vs[k + 1:], al)
                    brs.append(tree(nvs, al, False, hks))
                return 'destruct %s as [%s]; [ %s ]' % (v, ' | '.join(pats), ' | '.join(brs))
            if Ls:
                return ('' if WH else pre) + dec(v, sub, Ls, vs[:k] + vs[k + 1:], alive, hks)
        cl = close(alive)
        return cl if WH and cl.startswith('case (') else pre + cl
    def dec(v, sub, Ls, rest, alive, hks):
        if not Ls:
            al = {h for h in alive if sub[h][0] == 'var'}
            return tree(keep_only(rest, al), al, True, hks)
        L = Ls[0]
        bk, hk, e = fresh('bk'), fresh('hk'), fresh('e')
        lit = l2r.string_lit(L)
        mine = hks + [hk]
        falseb = dec(v, sub, Ls[1:], rest, {h for h in alive if sub[h] != ('lit', L)}, mine)
        alt = {h for h in alive if sub[h] == ('lit', L) or sub[h][0] == 'var'}
        rv = ' '.join(mine + [h for h in order if h in alt])
        trueb = ('assert (%s : LeanImport.Lean.eq %s %s) by (destruct (%s : LeanImport.Lean.eq %s %s); '
                 'exact (LeanImport.Lean.eq_refl _)); revert %s; destruct %s; intros %s; %s'
                 % (e, lit, v, hk, v, lit, rv, e, rv, tree(keep_only(rest, alt), alt, True, mine)))
        return (LZ + '; ' if WH else '') + ('destruct (%s %s %s) as [%s %s]; destruct %s; [ %s | %s ]'
                % (sdec, v, lit, bk, hk, bk, falseb, trueb))
    vs = [(v, {h: ts[i] for h, _, ts in hs}) for i, v in enumerate(dv)]
    return ['Proof.', '  intros %s.' % ' '.join(ctx), '  %s.' % tree(vs, set(order), False, []), 'Qed.']

def gen_eq(names, levels, exprs, decls, mname, ename, base, insts=(0, 1), stmts=None):
    # insts: the instances to write (main_eqs: the instance-1 rule); instance 1 only if the equation has a
    # universe parameter; stmts (a dict): the statement of each instance written
    kind, d = decls[ename]
    ps = [l2r.lean_str(names[x]) for x in d.get('levelParams', [])]
    mt, md = decls[mname]
    rname = l2r.rocq_name(names[ename])
    out = []
    insts = [i for i in insts if i == 0 or ps]
    for inst in insts:
        p = PolyP(names, levels, exprs, decls, {u: ('SProp' if inst >> j & 1 else u) for j, u in enumerate(ps)})
        if algebraic(p, ename, inst):
            raise Refused('the equation has algebraic universes at instance %d' % inst)
        binders, concl = eq_parts(p, d['type'])
        f, args = app_spine(p, concl)
        if const_name(p, f) != 'Eq' or len(args) != 3:
            raise Refused('the conclusion is not an equation')
        lf, largs = app_spine(p, args[1])
        if 'const' not in p.exprs[lf] or p.exprs[lf]['const']['name'] != mname:
            raise Refused('the left side is not the matcher applied')
        # the number of discriminants: the arguments of the matcher's motive; the motive is the binder
        # that the matcher type's conclusion applies, after the matcher's parameters (Lean's
        # MatcherInfo.numParams: v_surfaceArguments and v_pattern of
        # _private.LeanCodegen.EmitC.Ready.Labels.0.LeanCodegen.EmitC.Direct.emitFullApplication.match_1,
        # whose eq_2 got the plain eq_refl proof while its overlap hypothesis was not seen:
        # "cannot unify ... match_1 .. v_h_1 v_h_2 and v_h_2 v_x")
        mb, mc = eq_parts(p, md['type'])
        mh = p.exprs[app_spine(p, mc)[0]]
        if 'bvar' not in mh or mh['bvar'] >= len(mb):
            raise Refused("the matcher type's conclusion is not its motive applied")
        npar = len(mb) - 1 - mh['bvar']
        nd = len(eq_parts(p, mb[npar]['type'])[0])
        nb = len(binders)
        discr = largs[npar + 1:npar + 1 + nd]
        # overlap hypotheses: the binders after the alternatives whose type ends in False
        hyps, nested, depth, lits = [], set(), 0, []
        # the trailing block of binders whose type ends in False (the overlap hypotheses come last)
        tail = len(binders)
        while tail > 0 and const_name(p, eq_parts(p, binders[tail - 1]['type'])[1]) == 'False':
            tail -= 1
        for j, b in enumerate(binders):
            hb, hc = eq_parts(p, b['type'])
            if const_name(p, hc) != 'False' or not hb:
                continue
            # k: the hypothesis's equations, its last binders; one per discriminant (k = nd), or fewer, under
            # the short-overlap rule (an import stopped at
            # _private.LeanCodegen.CompCert.V318.Semantics.Steps.0.LeanCodegen.CompCert.V318.Clight.Statement.
            # sourceSequence.match_1.eq_2, "cannot unify .. match_1 v_motive v_result .._skip v_h_1 v_h_2 v_h_3
            # .. and v_h_2 v_result"): 1 <= k < nd in the trailing block, Lean's form where an earlier
            # alternative has a variable at a discriminant that the equation's own pattern fixes
            # (`| .skip, result | result, .skip => result | _, _ => ..`: eq_2's `result = .skip -> False`;
            # LeanCodegen.Source.Model.primBase?.match_1.eq_36: `x = ``Nat.add -> x_1 = [va, vb] -> False`,
            # the state a variable in every alternative); each case is closed as the full ones are, with k
            # eq_refl
            k = 0
            while k < len(hb) and const_name(p, app_spine(p, hb[len(hb) - 1 - k]['type'])[0]) == 'Eq':
                k += 1
            if k >= nd:
                k = nd
            elif k == 0 or j < tail:
                continue
            nc = 0
            for x in hb[-k:]:
                _, eargs = app_spine(p, x['type'])
                if flat_pattern(p, eargs[2], 0):
                    continue
                # the nested rule: every field of the pattern is a variable, a proof (a constructor of
                # an inductive in Prop: irrelevant in SProp) or again a constructor pattern, at any
                # depth; each nested constructor is one more destruct of a hypothesis of its inductive
                nc += nested_nodes(p, eargs[2], nested, top=True, lits=lits)
            depth = max(depth, nc)
            # (binder, its other binders (the pattern variables), its equations)
            hyps.append((j, len(hb) - k, k))
        ctx, parts = statement(p, d, binders)
        body_ctx = ctx
        lhs_rhs = p.pr(concl, body_ctx)
        uni = '@{%s}' % ' '.join(u for u in ps if (inst >> ps.index(u) & 1) == 0) if inst == 0 and ps else ''
        lemma = base + ('_inst%d' % inst if inst else '')
        attr = '#[universes(polymorphic)] ' if uni else ''
        out.append('%sLemma %s%s :' % (attr, lemma, uni))
        out.append('  forall %s,' % ('\n    '.join(parts)))
        out.append('  %s.' % lhs_rhs)
        if stmts is not None:
            stmts[inst] = '\n'.join(parts) + '\n' + lhs_rhs
        refl = 'LeanImport.Lean.eq_refl' if inst == 0 or not ps else 'LeanImport.Lean.eq_refl_inst1'
        # the string rule (at instance 1 the motive is in SProp: the two sides are proofs, convertible)
        mc = p.exprs[lf]['const']
        sproof = string_proof(p, md['value'], discr, refl, mc) if inst == 0 and 'value' in md else None
        if sproof is not None and hyps:
            raise Refused('an overlap hypothesis in a match on string literals')
        if sproof is not None:
            out.extend(sproof)
        elif inst == 0 and hyps and string_literals(p, md['value'], [], set(), tests=True):
            sop = string_overlap_proof(p, md['value'], ctx, nb, binders, discr, hyps, nd, refl, mc)
            # the size limit: in the order every constructor first, the case tree is the
            # product of the destructs of every discriminant that some overlap pattern fixes, each leaf deciding
            # the literals; at check_sound's closure, LeanCodegen.Source.Model.primBase?.match_1.eq_36 (34 short
            # hypotheses, each 2 equations of the 3 discriminants) gives 15.3 MB; in column order it
            # is 0.16 MB; over the limit the equation is refused (no replacement: the import checks Lean's proof)
            n = sum(len(x) + 1 for x in sop)
            if n > SOP_MAX:
                raise Refused('the string-overlap case tree has %d characters (limit %d)' % (n, SOP_MAX))
            out.extend(sop)
        elif lits:
            raise Refused('an overlap hypothesis with a string literal in a match that tests no literal')
        elif inst == 0 and hyps:
            vars_ = []
            for a in discr:
                o = exprs[a]
                if 'bvar' in o:
                    vars_.append(ctx[nb - 1 - o['bvar']])
                else:
                    # a constructor pattern (the nested rule: any parameters, nested fields, proofs)
                    nested_nodes(p, a, set(), top=True)
            # the variables that Lean's overlap hypotheses equate to a pattern after its injection (the
            # discriminant `some val` of a match on an Option: `val = .dflt n -> False`), after the
            # discriminant variables, each once
            for j, _, k in hyps:
                hb = eq_parts(p, binders[j]['type'])[0]
                for i in range(len(hb) - k, len(hb)):
                    b = exprs[app_spine(p, hb[i]['type'])[1][1]].get('bvar')
                    # an index below i is one of the hypothesis's own binders, not a variable of the lemma
                    if b is not None and b >= i and ctx[j - 1 - (b - i)] not in vars_:
                        vars_.append(ctx[j - 1 - (b - i)])
            alts = ['exact (%s _)' % refl]
            for j, nv, k in hyps:
                alts.append('case (%s%s%s)' % (ctx[j], ' _' * nv, ' (%s _)' % refl * k))
            out.append('Proof.')
            out.append('  intros %s.' % ' '.join(ctx))
            out.append('  %s;' % '; '.join('destruct %s' % v for v in vars_) if vars_ else '  idtac;')
            if not nested:
                out.append('  first\n    [ %s ].' % '\n    | '.join(alts))
            else:
                # each nested field: `match goal` picks a hypothesis of the field's inductive (backtracking
                # over them), destructs it and closes every case, at most `depth` times
                tys = sorted(nested)
                tac = 'first [ %s ]' % ' | '.join(alts)
                for k in range(depth):
                    tac = 'first [ %s | match goal with %s end ]' % (' | '.join(alts), ' '.join(
                        '| [ t%d : %s |- _ ] => destruct t%d; %s' % (k, ty, k, tac) for ty in tys))
                out.append('  %s.' % tac)
            out.append('Qed.')
        else:
            out.append('Proof. intros. exact (%s _). Qed.' % refl)
        out.append('Register %s as lean.%s%s.checked.' % (lemma, rname, '_inst%d' % inst if inst else ''))
    return out

# ---- the function equations of a string-literal match ----
# A function F defined by a match on string literals (Lean: F's value is `fun x_1 .. x_n => M motive x_1 .. x_n
# h_1 .. h_m`, M a matcher whose equations get the string rule's replacement above) has the equations F.eq_k :
# `forall vars, F e_1 .. e_n = rhs_k`, which Lean proves by Eq.refl: the import checks that proof by deciding
# each string literal of the match in the plugin's unary Nat (LeanCodegen.Source.Model.primBase?.eq_1 and eq_2
# over 120 s each in Fail mode; eq_1 .. eq_35 'Timed out' at the Skip limit 30 s).  The replacement of F.eq_k is the matcher's own equation
# after one delta step of F: `fun vars => M.eq_k motive pv_1 .. pv_j h_1 .. h_m`, with the motive and the
# alternatives those of F's value at x_i := e_i, and pv the pattern variables of M.eq_k, found by matching
# M.eq_k's patterns (constructors applied to variables) against e_1 .. e_n.  The kernel checks it at Qed: the
# inferred type `M motive e h = h_k pv` against the statement `F e = rhs_k` unfolds F (the matcher is made
# opaque to the conversion for the lemma only, `Strategy opaque`, so no string decision is computed), and
# `h_k pv` against rhs_k by beta.  Only equations whose matcher equation is written by the string rule
# here are replaced (the others keep Lean's proof); no new trust (the lemma is a Rocq proof, registered as
# lean.<F.eq_k>.checked, whose type the plugin compares with the exported one, lean.ml declare_def).
def loose_bvars(p, k, depth=0, memo=None):
    # whether expression k has a bound variable that is free at depth (a closed subterm prints the same in any
    # context)
    if memo is None: memo = {}
    key = (k, depth)
    if key in memo: return memo[key]
    o = p.exprs[k]
    if 'bvar' in o: r = o['bvar'] >= depth
    elif 'app' in o: r = loose_bvars(p, o['app']['fn'], depth, memo) or loose_bvars(p, o['app']['arg'], depth, memo)
    elif 'lam' in o or 'forallE' in o:
        b = o.get('lam') or o.get('forallE')
        r = loose_bvars(p, b['type'], depth, memo) or loose_bvars(p, b['body'], depth + 1, memo)
    elif 'letE' in o:
        b = o['letE']
        r = loose_bvars(p, b['type'], depth, memo) or loose_bvars(p, b['value'], depth, memo) or \
            loose_bvars(p, b['body'], depth + 1, memo)
    elif 'mdata' in o: r = loose_bvars(p, o['mdata']['expr'], depth, memo)
    elif 'proj' in o: r = loose_bvars(p, o['proj']['struct'], depth, memo)
    else: r = False
    memo[key] = r
    return r

def gen_feq(names, levels, exprs, decls, fidx, eidx, midx, meidx, mlemma, base):
    """The checked replacement of the function equation eidx (F.eq_k, F = fidx) by the matcher equation
    meidx (M.eq_k, M = midx) whose replacement lemma is mlemma (written by main_eqs in this run)."""
    p = PolyP(names, levels, exprs, decls, {})
    kind, d = decls[eidx]
    if d.get('levelParams'):
        raise Refused('a universe-polymorphic function equation')
    fk, fd = decls[fidx]
    if fk != 'def' or 'value' not in fd or fd.get('levelParams'):
        raise Refused('the function is not a definition without universe parameters')
    lams, body = [], fd['value']
    while 'lam' in exprs[body]:
        lams.append(exprs[body]['lam'])
        body = exprs[body]['lam']['body']
    n = len(lams)
    mh, margs = app_spine(p, body)
    if 'const' not in exprs[mh] or exprs[mh]['const']['name'] != midx:
        raise Refused("the function's value is not the matcher applied")
    mt, mdd = decls[midx]
    tb, tc = eq_parts(p, mdd['type'])
    th = p.exprs[app_spine(p, tc)[0]]
    if 'bvar' not in th or th['bvar'] >= len(tb):
        raise Refused("the matcher type's conclusion is not its motive applied")
    npar = len(tb) - 1 - th['bvar']
    nd = len(eq_parts(p, tb[npar]['type'])[0])
    if len(margs) != len(tb):
        raise Refused('the matcher is not applied to exactly its %d arguments' % len(tb))
    disc = range(npar + 1, npar + 1 + nd)
    for i in disc:
        o = exprs[margs[i]]
        if 'bvar' not in o or o['bvar'] >= n:
            raise Refused("a discriminant of the function's value is not one of its arguments")
    # the matcher equation: binders, left side
    mb, mconcl = eq_parts(p, decls[meidx][1]['type'])
    nb = len(mb)
    f2, a2 = app_spine(p, mconcl)
    if const_name(p, f2) != 'Eq' or len(a2) != 3:
        raise Refused("the matcher equation's conclusion is not an equation")
    ml, mlargs = app_spine(p, a2[1])
    if 'const' not in exprs[ml] or exprs[ml]['const']['name'] != midx or len(mlargs) != len(tb):
        raise Refused("the matcher equation's left side is not the matcher applied")
    # every argument of M.eq_k's left side but the discriminants is one of its binders (params, motive,
    # alternatives), given by the function's value
    inst = {}
    role = {}
    for i in range(len(tb)):
        if i in disc: continue
        o = exprs[mlargs[i]]
        if 'bvar' not in o:
            raise Refused("an argument of the matcher equation's left side is not a binder")
        role[nb - 1 - o['bvar']] = i
    # the function equation: binders, F applied to n arguments
    eb, econcl = eq_parts(p, d['type'])
    f3, a3 = app_spine(p, econcl)
    if const_name(p, f3) != 'Eq' or len(a3) != 3:
        raise Refused('the conclusion is not an equation')
    fl, flargs = app_spine(p, a3[1])
    if 'const' not in exprs[fl] or exprs[fl]['const']['name'] != fidx or len(flargs) != n:
        raise Refused('the left side is not the function applied to its %d arguments' % n)
    for b in eb:
        if const_name(p, eq_parts(p, b['type'])[1]) == 'False':
            raise Refused('an overlap hypothesis')
    ctx, parts = statement(p, d, eb)
    # the function's arguments x_i := e_i (printed in the equation's context); the names of ctx stay in the
    # context so that no binder of a printed alternative captures a variable of e_i
    sub = [p.pr(a, ctx) for a in flargs]
    sub = [s if s.startswith('(') else '(%s)' % s for s in sub]
    sctx = ctx + sub
    for b, i in role.items():
        inst[b] = p.pr(margs[i], sctx)
    memo = {}
    def match(pa, t):
        po, to = exprs[pa], exprs[t]
        if 'mdata' in po: return match(po['mdata']['expr'], t)
        if 'mdata' in to: return match(pa, to['mdata']['expr'])
        if 'bvar' in po:
            b = nb - 1 - po['bvar']
            if b in role or b < 0:
                raise Refused('a pattern names a binder that is not a pattern variable')
            s = p.pr(t, ctx)
            if inst.get(b, s) != s:
                raise Refused('a pattern variable at two different terms')
            inst[b] = s
            return
        if not loose_bvars(p, pa, 0, memo):
            if p.pr(pa, []) != p.pr(t, ctx):
                raise Refused('a pattern constant that is not the argument of the left side')
            return
        if 'app' in po and 'app' in to:
            match(po['app']['fn'], to['app']['fn'])
            match(po['app']['arg'], to['app']['arg'])
            return
        raise Refused('a pattern that is not a constructor applied to variables or constants')
    for i in disc:
        match(mlargs[i], flargs[n - 1 - exprs[margs[i]]['bvar']])
    miss = [l2r.lean_str(names[mb[b]['name']]) for b in range(nb) if b not in inst]
    if miss:
        raise Refused('the binders %s of the matcher equation are not determined' % ', '.join(miss))
    mrocq = p.const(exprs[mh]['const'])   # the instance the function's value uses (M.eq_k's own is polymorphic)
    rname = l2r.rocq_name(names[eidx])
    out = ['Strategy opaque [%s].' % mrocq,
           'Lemma %s :' % base,
           '  forall %s,' % '\n    '.join(parts),
           '  %s.' % p.pr(econcl, ctx),
           'Proof.',
           '  intros %s.' % ' '.join(ctx),
           '  exact (@%s\n    %s).' % (mlemma, '\n    '.join(inst[b] for b in range(nb))),
           'Qed.',
           'Strategy transparent [%s].' % mrocq,
           'Register %s as lean.%s.checked.' % (base, rname)]
    if not parts:
        out[2] = '  forall,'   # not reached: an equation of a match has its pattern variables
    return out

def feq_file(p, ename, k):
    comps = [c for c in p.names[ename] if not isinstance(c, tuple)][:-1]
    fn = comps[-1] if comps else 'Fun'
    ns = comps[-2] if len(comps) >= 2 else ''
    return '%s%sEq%s' % (camel(ns), camel(fn), k)


def main_eqs(argv):
    lst = '--list' in argv
    argv = [a for a in argv if a != '--list']
    declared = None
    if '--declared' in argv:
        k = argv.index('--declared')
        declared = set(open(argv[k + 1]).read().split())
        del argv[k:k + 2]
    export, outdir = argv[0], argv[1]
    names, levels, exprs, decls = l2r.load(export)
    p0 = l2r.P(names, levels, exprs, {})
    sparse = {}   # matcher name index -> whether its value names a _sparseCasesOn_<k>
    def is_sparse(m):
        if m not in sparse:
            kind, d = decls.get(m, (None, {}))
            acc = set()
            if kind == 'def' and 'value' in d:
                p0.consts(d['value'], acc, set())
            sparse[m] = any(re.search(r'\._sparseCasesOn_\d+$', c) for c in acc)
        return sparse[m]
    eqs = []
    for idx, (kind, d) in decls.items():
        comps = [c for c in names[idx] if not isinstance(c, tuple)]
        if kind != 'thm' or len(comps) < 2 or not re.fullmatch(r'eq_\d+', comps[-1]) \
                or not re.fullmatch(r'match_\d+', comps[-2]):
            continue
        if declared is not None and l2r.lean_str(names[idx]) not in declared:
            continue
        _, concl = eq_parts(p0, d['type'])
        f, args = app_spine(p0, concl)
        if const_name(p0, f) != 'Eq' or len(args) != 3:
            continue
        lf, _ = app_spine(p0, args[1])
        if 'const' not in exprs[lf] or not is_sparse(exprs[lf]['const']['name']):
            continue
        eqs.append((l2r.lean_str(names[idx]), idx, exprs[lf]['const']['name']))
    eqs.sort()
    at1 = used_at_inst1(levels, exprs, {ename for _, ename, _ in eqs})
    drc = []
    def delta_rocq():
        # the Rocq names of the constants that FILE declares (once)
        if not drc:
            drc.append({l2r.rocq_name(c) for c in names.values() if c and l2r.lean_str(c) in declared})
        return drc[0]
    done, used, pairs, n1 = 0, {}, [], 0
    srule = {}   # matcher equation index -> its replacement lemma, written by the string rule
    sbym = {}    # (matcher index (the left side's head), k) -> the index of its equation eq_k in srule
    for en, ename, mname in eqs:
        base = eq_file(p0, ename, int(re.search(r'eq_(\d+)$', en).group(1)))
        if base in used and used[base] != en:
            import hashlib
            base += 'H' + hashlib.sha1(en.encode()).hexdigest()[:6]
        used[base] = en
        insts = [0]
        if decls[ename][1].get('levelParams'):
            mn = l2r.lean_str(names[mname])
            if ename not in at1:
                pass   # not used at instance 1: the plugin never declares that instance
            elif declared is not None and mn not in declared:
                print('instance 1 not written: %s: its matcher %s is not declared in this export (the step\'s)'
                      % (en, mn), file=sys.stderr)
            else:
                insts.append(1)
        try:
            stmts = {}
            text = gen_eq(names, levels, exprs, decls, mname, ename, base, insts, stmts)
            if 1 in insts and declared is not None:
                # every other constant that instance 1's statement names at an instance that instance 0's
                # does not name must be declared in this export too (split.py declares it upfront)
                new = inst_names(stmts[1]) - inst_names(stmts[0])
                miss = sorted(t for t in new if t.rsplit('_inst', 1)[0] not in delta_rocq())
                if miss:
                    print('instance 1 not written: %s: it names %s, of the step' % (en, ', '.join(miss)),
                          file=sys.stderr)
                    insts = [0]
                    text = gen_eq(names, levels, exprs, decls, mname, ename, base, insts)
        except (Refused, SystemExit) as r:
            # SystemExit: l2r.py's printer stops on a case it does not handle; that equation alone is refused
            print('refused: %s: %s' % (en, r), file=sys.stderr)
            continue
        head = ['(* The checked replacement (patches 0009 and 0011) of the equation',
                '   %s' % en,
                '   of a match compiled with _sparseCasesOn, written by roots/gen_sparse.py eqs: the',
                '   statement is Lean\'s, the proof is the general one of a match equation (gen_sparse.py). *)']
        if any(re.match(r'  (destruct|case) \(\S+ str_s\d+ ', t) for t in text):
            head[-1] = ('   statement is Lean\'s, the proof is the string-literal rule of a match equation'
                        ' (gen_sparse.py). *)')
        if not lst:
            tmp = os.path.join(outdir, base + '.v.part%d' % os.getpid())   # rows run in parallel
            with open(tmp, 'w') as fh:
                fh.write('\n'.join(head + text) + '\n')
            os.replace(tmp, os.path.join(outdir, base + '.v'))
        pairs.append('%s=%s.v:%s' % (en, base, base))
        if any(re.match(r'  (destruct|case) \(\S+ str_s\d+ ', t) for t in text):
            srule[ename] = base
            sbym[(mname, int(re.search(r'eq_(\d+)$', en).group(1)))] = ename
        done += 1
        n1 += 1 in insts
    # the function equations F.eq_k of the string-rule matches (gen_feq above)
    nf = 0
    if srule:
        key = lambda comps: tuple(c if isinstance(c, str) else tuple(c) for c in comps)
        index = {key(names[i]): i for i in decls}
        feqs = []
        for idx, (kind, d) in decls.items():
            comps = [c for c in names[idx] if not isinstance(c, tuple)]
            if kind != 'thm' or len(comps) < 2 or not re.fullmatch(r'eq_\d+', comps[-1]) \
                    or re.fullmatch(r'match_\d+', comps[-2]):
                continue
            en = l2r.lean_str(names[idx])
            if declared is not None and en not in declared:
                continue
            fidx = index.get(key(names[idx][:-1]))
            if fidx is None or decls[fidx][0] != 'def' or 'value' not in decls[fidx][1]:
                continue
            e = decls[fidx][1]['value']
            while 'lam' in exprs[e]:
                e = exprs[e]['lam']['body']
            h = app_spine(p0, e)[0]
            if 'const' not in exprs[h]:
                continue
            midx = exprs[h]['const']['name']
            # the matcher's equation eq_k (Lean names it _private.<module>.0.<matcher>.eq_k: found by the head of
            # its left side, as main_eqs read it)
            meidx = sbym.get((midx, int(comps[-1][3:])))
            if meidx not in srule:
                continue
            feqs.append((en, idx, fidx, midx, meidx))
        feqs.sort()
        for en, idx, fidx, midx, meidx in feqs:
            base = feq_file(p0, idx, int(re.search(r'eq_(\d+)$', en).group(1)))
            if base in used and used[base] != en:
                import hashlib
                base += 'H' + hashlib.sha1(en.encode()).hexdigest()[:6]
            used[base] = en
            try:
                text = gen_feq(names, levels, exprs, decls, fidx, idx, midx, meidx, srule[meidx], base)
            except (Refused, SystemExit) as r:
                print('refused: %s: %s' % (en, r), file=sys.stderr)
                continue
            head = ['(* The checked replacement of the function equation',
                    '   %s' % en,
                    '   of a match on string literals, written by roots/gen_sparse.py eqs (gen_feq): the',
                    '   statement is Lean\'s, the proof is the matcher equation %s' % l2r.lean_str(names[meidx]),
                    '   (its replacement %s) after one delta step of the function. *)' % srule[meidx]]
            if not lst:
                tmp = os.path.join(outdir, base + '.v.part%d' % os.getpid())
                with open(tmp, 'w') as fh:
                    fh.write('\n'.join(head + text) + '\n')
                os.replace(tmp, os.path.join(outdir, base + '.v'))
            pairs.append('%s=%s.v:%s' % (en, base, base))
            nf += 1
    if pairs:
        # the equations' own group (split.py @alone): no other file is loaded before them
        if not lst:
            tmp = os.path.join(outdir, 'SparseMatchEqs.v.part%d' % os.getpid())
            with open(tmp, 'w') as fh:
                fh.write('(* The group of the match equations of roots/gen_sparse.py eqs (split.py @alone): '
                         'the replacements that follow it load no other file. *)\n')
            os.replace(tmp, os.path.join(outdir, 'SparseMatchEqs.v'))
        print('@alone=SparseMatchEqs.v')
        print('\n'.join(pairs))
    print('gen_sparse eqs: %d equations of %d sparse matches' % (done, sum(1 for v in sparse.values() if v)),
          file=sys.stderr)
    print('gen_sparse eqs: %d at instance 1 too' % n1, file=sys.stderr)
    print('gen_sparse eqs: %d function equations of %d string-rule match equations (one delta step)' % (nf, len(srule)),
          file=sys.stderr)
    return 0

# ---- the kernel evaluations that decide strings ----
# gen_sparse.py kevals EXPORT OUTDIR [--declared FILE] [--list]: for every theorem T of EXPORT without universe
# parameters whose statement is an equation `@Eq A l r` of closed terms and whose proof is `Eq.refl` (a kernel
# evaluation: LeanCodegen.Tactic.Kernel's `kernel_eval x : T := e` states `e = .ok x` and proves it by
# `Eq.refl`, as LeanCodegen.EndToEnd.lp64Header_eq), and whose statement's closure (the constants of its type,
# then of every definition's value they reach) names instDecidableEqString, write OUTDIR/KernelEval<Ns><T>.v,
# T's checked replacement: Lean's statement (printed by l2r.py) and the proof `StrDecRule.str_rule`, the
# equal-literal rule of RootStrDec.v (a decision of two equal literals is destructed, never computed:
# the kernel's check of "obj" against "obj" does not finish in 120 s); and print the split.py pairs
# "@alone=RootStrDec.v" (loaded once, before the first of them) and NAME=<File>.v:<Lemma>.  The import checks
# the replacement's statement against the exported one and the kernel checks its proof at Qed; a theorem whose
# statement l2r.py does not print is refused ("refused: NAME: reason" on stderr) and keeps Lean's proof.
# --declared FILE: only the theorems named in FILE (the names a row's delta declares).
def main_kevals(argv):
    lst = '--list' in argv
    argv = [a for a in argv if a != '--list']
    declared = None
    if '--declared' in argv:
        k = argv.index('--declared')
        declared = set(open(argv[k + 1]).read().split())
        del argv[k:k + 2]
    export, outdir = argv[0], argv[1]
    names, levels, exprs, decls = l2r.load(export)
    p0 = l2r.P(names, levels, exprs, {})
    by_name = {l2r.lean_str(names[i]): i for i in decls}
    val_consts = {}
    def consts_of(e):
        acc = set()
        p0.consts(e, acc, set())
        return acc
    def decides_strings(ty):
        seen, st = set(), list(consts_of(ty))
        while st:
            c = st.pop()
            if c in seen:
                continue
            seen.add(c)
            if c == 'instDecidableEqString':
                return True
            i = by_name.get(c)
            if i is None:
                continue
            kind, d = decls[i]
            if kind in ('def', 'opaque') and 'value' in d:
                if i not in val_consts:
                    val_consts[i] = consts_of(d['value'])
                st.extend(val_consts[i])
        return False
    def closed(e):
        # no loose bound variable (the statement of a kernel evaluation has no binder)
        o = exprs[e]
        if 'bvar' in o:
            return False
        for key in ('app', 'mdata'):
            if key in o:
                return all(closed(v) for kk, v in o[key].items() if isinstance(v, int) and v in exprs)
        return not any(key in o for key in ('lam', 'forallE', 'letE', 'proj'))
    found = []
    for idx, (kind, d) in decls.items():
        if kind != 'thm' or d.get('levelParams') or 'value' not in d:
            continue
        en = l2r.lean_str(names[idx])
        if declared is not None and en not in declared:
            continue
        f, args = app_spine(p0, d['type'])
        if const_name(p0, f) != 'Eq' or len(args) != 3:
            continue
        vf, vargs = app_spine(p0, d['value'])
        if const_name(p0, vf) != 'Eq.refl':
            continue
        if not (closed(args[1]) and closed(args[2])) or not decides_strings(d['type']):
            continue
        found.append((en, idx))
    found.sort()
    pairs = []
    for en, idx in found:
        comps = [c for c in names[idx] if not isinstance(c, tuple)]
        base = 'KernelEval' + camel(comps[-2] if len(comps) >= 2 else '') + camel(comps[-1])
        try:
            stmt = p0.pr(decls[idx][1]['type'], [])
        except (Refused, SystemExit) as r:
            print('refused: %s: %s' % (en, r), file=sys.stderr)
            continue
        text = ['(* The checked replacement of the kernel evaluation',
                '   %s' % en,
                '   (a closed equation proved by Eq.refl whose closure decides strings), written by roots/gen_sparse.py',
                '   kevals: the statement is Lean\'s, the proof is the equal-literal rule StrDecRule.str_rule',
                '   of RootStrDec.v (split.py @alone=RootStrDec.v loads it once, before the first of these files). *)',
                'Lemma %s : %s.' % (base, stmt),
                'Proof. StrDecRule.str_rule. Qed.',
                'Register %s as lean.%s.checked.' % (base, l2r.rocq_name(names[idx]))]
        if not lst:
            tmp = os.path.join(outdir, base + '.v.part%d' % os.getpid())
            with open(tmp, 'w') as fh:
                fh.write('\n'.join(text) + '\n')
            os.replace(tmp, os.path.join(outdir, base + '.v'))
        pairs.append('%s=%s.v:%s' % (en, base, base))
    if pairs:
        print('@alone=RootStrDec.v')
        print('\n'.join(pairs))
    print('gen_sparse kevals: %d kernel evaluations that decide strings' % len(pairs), file=sys.stderr)
    return 0

if __name__ == '__main__' and sys.argv[1:2] == ['kevals']:
    sys.exit(main_kevals(sys.argv[2:]))

if __name__ == '__main__' and sys.argv[1:2] == ['eqs']:
    sys.exit(main_eqs(sys.argv[2:]))

P = 'LeanCodegen_EmitC_Surface_CType'
# constructor, [(arg, type)], [recursive args (ih order)], list-typed recursive args
CTORS = [
 ('void', [], [], []), ('bool', [], [], []),
 ('char', [('signedness', 'LeanCodegen_EmitC_Surface_Signedness')], [], []),
 ('int', [('signedness', 'LeanCodegen_EmitC_Surface_Signedness')], [], []),
 ('long', [('signedness', 'LeanCodegen_EmitC_Surface_Signedness')], [], []),
 ('longLong', [('signedness', 'LeanCodegen_EmitC_Surface_Signedness')], [], []),
 ('uint8', [], [], []), ('uint16', [], [], []), ('uint32', [], [], []), ('uint64', [], [], []),
 ('size', [], [], []), ('float32', [], [], []), ('float64', [], [], []), ('leanObject', [], [], []),
 ('named', [('name', 'String')], [], []),
 ('pointer', [('element', P)], ['element'], []),
 ('array', [('element', P), ('length', 'Option_inst1 Nat')], ['element'], []),
 ('function', [('result', P), ('arguments', 'List_inst1 ' + P)], ['result'], ['arguments']),
 ('unprototypedFunction', [('result', P)], ['result'], []),
]
def sparse_file(name, lname, bits, sel):
    """The text of the checked replacement NAME of LEAN_NAME (handlers SEL, mask bits BITS)."""
    L = 'Datatypes.nil'
    for j in reversed(range(max(bits) + 1)):
        L = '(Datatypes.cons Datatypes.%s %s)' % ('true' if j in bits else 'false', L)
    M = '(RootBits.bn %s)' % L
    idx = [c for c, _, _, _ in CTORS]
    assert sorted(idx.index(c) for c in sel) == sorted(bits), 'mask does not match the selected constructors'

    def app(c, args):
        return '(%s_%s%s)' % (P, c, ''.join(' ' + a for a, _ in args)) if args else '%s_%s' % (P, c)
    def mot(t):
        return '((Nat_hasNotBit %s (%s_ctorIdx %s) -> motive_1 %s) -> motive_1 %s)' % (M, P, t, t, t)
    def rocq_name(n):
        # the plugin's names: "." -> "_", "?" -> "__q", a private prefix's ".0." -> "0."
        n = n.replace('.0.', '0.').replace('?', '__q')
        return '_'.join(n.split('.'))
    rname = rocq_name(lname)
    mask = sum(1 << b for b in bits)
    out = ['''(* Checked replacement (patch 0011) of %s,
   a universe-polymorphic [_sparseCasesOn] (handlers for %s, mask %d),
   at instance 0 (the motive in Type) and at instance 1 (in SProp, Lean's Prop).
   The import checks each else proof by computing [Nat.hasNotBit %d k] with
   its unary Nat (about 3 s for each constructor that is not handled at a mask
   of 65536; its 30 s Line Timeout).  Instance 0 is Lean's term with
   [RootBits.hasNotBit_bn] for those proofs (SProp, so the plugin finds type
   and body convertible); instance 1 is proved by cases on [t] with the same
   proofs (a proof in SProp, convertible with Lean's term at that instance).
   Generated by gen_sparse.py. *)''' % (lname, ', '.join(sel), mask, mask)]
    out.append('#[universes(polymorphic)] Definition %s@{u}' % name)
    out.append('  (motive_1 : %s -> Type@{u}) (t : %s)' % (P, P))
    for c in sel:
        args = dict((x[0], x) for x in CTORS)[c][1]
        binders = ''.join(' (%s : %s)' % a for a in args)
        out.append('  (%s : %smotive_1 %s)' % (c, 'forall%s, ' % binders if args else '', app(c, args)))
    out.append('  : (Nat_hasNotBit %s (%s_ctorIdx t) -> motive_1 t) -> motive_1 t :=' % (M, P))
    out.append('  %s_rec0@{u} (fun t0 : %s => %s)' % (P, P, mot('t0')))
    out.append('    (fun _ : List_inst1 %s => PUnit@{u})' % P)
    for k, (c, args, rec, lrec) in enumerate(CTORS):
        b = ''.join(' (%s : %s)' % a for a in args)
        b += ''.join(' (_ : %s)' % mot(r) for r in rec) + ''.join(' (_ : PUnit@{u})' for r in lrec)
        tc = app(c, args)
        ty = '(Nat_hasNotBit %s (%s_ctorIdx %s) -> motive_1 %s)' % (M, P, tc, tc)
        if c in sel:
            body = '%s%s' % (c, ''.join(' ' + a for a, _ in args))
        else:
            body = 'e (RootBits.hasNotBit_bn %s %d Logic.eq_refl)' % (L, k)
        out.append('    (fun%s (e : %s) => %s)' % (b, ty, body))
    out.append('    PUnit_unit@{u}')
    out.append('    (fun (head : %s) (_ : List_inst1 %s) (_ : %s) (_ : PUnit@{u}) => PUnit_unit@{u})' % (P, P, mot('head')))
    out.append('    t.')
    out.append('Register %s as lean.%s.checked.' % (name, rname))
    # instance 1: the motive in SProp; by cases on t (no recursor, no PUnit)
    out.append('Definition %s_inst1' % name)
    out.append('  (motive_1 : %s -> SProp) (t : %s)' % (P, P))
    for c in sel:
        args = dict((x[0], x) for x in CTORS)[c][1]
        binders = ''.join(' (%s : %s)' % a for a in args)
        out.append('  (%s : %smotive_1 %s)' % (c, 'forall%s, ' % binders if args else '', app(c, args)))
    out.append('  : (Nat_hasNotBit %s (%s_ctorIdx t) -> motive_1 t) -> motive_1 t :=' % (M, P))
    out.append('  match t as t0 return (Nat_hasNotBit %s (%s_ctorIdx t0) -> motive_1 t0) -> motive_1 t0 with' % (M, P))
    for k, (c, args, rec, lrec) in enumerate(CTORS):
        pat = '%s_%s%s' % (P, c, ''.join(' ' + a for a, _ in args))
        if c in sel:
            body = 'fun _ => %s%s' % (c, ''.join(' ' + a for a, _ in args))
        else:
            body = 'fun e => e (RootBits.hasNotBit_bn %s %d Logic.eq_refl)' % (L, k)
        out.append('  | %s => %s' % (pat, body))
    out.append('  end.')
    out.append('Register %s_inst1 as lean.%s_inst1.checked.' % (name, rname))
    return '\n'.join(out)


# ---- poly: the _sparseCasesOn replacements read from the export ----
# gen_sparse.py poly EXPORT OUTDIR [--declared FILE] [--list]: for every definition of EXPORT named
# ..._sparseCasesOn_<n> over LeanCodegen.EmitC.Surface.CType (its second binder, the major premise, has
# that type), read its handlers from its type (the binders between the major premise and the else
# premise, named by their constructors) and its mask from the else premise (`Nat.hasNotBit MASK
# t.ctorIdx`, which must be the sum of the handlers' constructor bits), write OUTDIR/<File>.v, the
# checked replacement of the hand mode above (sparse_file), and print its split.py argument
# NAME=<File>.v:<File>.  No file is bound by the number <n> of its _sparseCasesOn (lists.sh's poly_export
# calls this): Lean numbers them in the order it compiles the
# matches, so a change of the function renumbers them (at one form of
# CType.structuralEq: _sparseCasesOn_4 handles bool, SparseCasesOn4.v handles int, "the exported type
# is not convertible to the one of SparseCasesOn4").  The import still checks each file against the
# exported definition (type and body convertible), so a wrong reading fails there.  A _sparseCasesOn
# over another type, or whose handlers or mask this reading does not match, is refused with a line
# "refused: NAME: reason" on stderr and keeps Lean's definition.  <File> is Sparse_ and the Lean name
# without its private prefix and its leading LeanCodegen., "." as "_" and "?" as "q".
def main_poly(argv):
    lst = '--list' in argv
    argv = [a for a in argv if a != '--list']
    declared = None
    if '--declared' in argv:
        k = argv.index('--declared')
        declared = set(open(argv[k + 1]).read().split())
        del argv[k:k + 2]
    export, outdir = argv[0], argv[1]
    names, levels, exprs, decls = l2r.load(export)
    def nm(i):
        return '.'.join(str(c[1]) if isinstance(c, tuple) else c for c in names[i])
    kids = {'app': ('fn', 'arg'), 'forallE': ('type', 'body'), 'lam': ('type', 'body'),
            'letE': ('type', 'value', 'body'), 'mdata': ('expr',), 'proj': ('struct',)}
    def nat_vals(e, out):
        o = exprs[e]
        if 'natVal' in o:
            out.append(int(o['natVal']))
        for key, fields in kids.items():
            if key in o:
                for fld in fields:
                    if fld in o[key]:
                        nat_vals(o[key][fld], out)
        return out
    ctor = [c for c, _, _, _ in CTORS]
    pairs, refused, files = [], 0, 0
    for idx, (kind, d) in sorted(decls.items(), key=lambda kv: nm(kv[0])):
        lname = nm(idx)
        if kind != 'def' or not re.search(r'\._sparseCasesOn_\d+$', lname):
            continue
        if declared is not None and lname not in declared:
            continue
        e, bs = exprs[d['type']], []
        while 'forallE' in e:
            f = e['forallE']
            bs.append((nm(f['name']), f['type']))
            e = exprs[f['body']]
        major = exprs[bs[1][1]] if len(bs) > 1 else {}
        if 'const' not in major or nm(major['const']['name']) != 'LeanCodegen.EmitC.Surface.CType':
            continue   # not over CType: not this mode's
        if len(bs) < 4 or not bs[-1][0].split('.')[0] == 'else':
            print('refused: %s: no else premise last' % lname, file=sys.stderr); refused += 1; continue
        sel = [b for b, _ in bs[2:-1]]
        bad = [c for c in sel if c not in ctor]
        if bad:
            print('refused: %s: handlers that are not CType constructors: %s' % (lname, ' '.join(bad)), file=sys.stderr)
            refused += 1; continue
        bits = sorted(ctor.index(c) for c in sel)
        mask = sum(1 << b for b in bits)
        lits = nat_vals(bs[-1][1], [])
        if mask not in lits:
            print('refused: %s: the else premise has no mask %d (literals %s)' % (lname, mask, lits), file=sys.stderr)
            refused += 1; continue
        short = re.sub(r'^_private\.[^ ]*?\.0\.', '', lname)
        short = re.sub(r'^LeanCodegen\.', '', short)
        fname = 'Sparse_' + short.replace('.', '_').replace('?', 'q')
        if not lst:
            with open(os.path.join(outdir, fname + '.v'), 'w') as fh:
                fh.write(sparse_file(fname, lname, bits, sel) + '\n')
        files += 1
        pairs.append('%s=%s.v:%s' % (lname, fname, fname))
    print('gen_sparse poly: %d replacements of _sparseCasesOn over CType%s, %d refused'
          % (files, '' if lst else ' written', refused), file=sys.stderr)
    print(' '.join(pairs))
    return 0

if __name__ == '__main__' and sys.argv[1:2] == ['poly']:
    sys.exit(main_poly(sys.argv[2:]))

if __name__ == '__main__':
    print(sparse_file(sys.argv[1], sys.argv[2], [int(b) for b in sys.argv[3].split(',')], sys.argv[4:]))
