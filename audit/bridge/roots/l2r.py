#!/usr/bin/env python3
# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Authors: Robert Joseph George
"""l2r.py EXPORT.ndjson [--deps] [--checked NAME=FILE:CHECKED]... NAME...: print the type of each
Lean constant NAME of a lean4export (format 3.1.0) export as a Rocq term with rocq-lean-import's
names (the statements of the checked replacements Enc*.v and
ParseFirstByte*MoreIffBV.v are generated with it).  --checked takes an entry of lists.sh: the
import declares no constant for a NAME with a checked replacement and uses CHECKED instead
(lean.ml declare_def), so its uses are printed as CHECKED (at universe instance 0 only; the script
stops with an error at another instance).

The names follow the plugin (leanName.ml, lean.ml name_for_core): the components joined with "_", a
numeric component appended to the previous one, Rocq's ascii_of_ident for other characters ("₄" is
"_UU2084_"), "?" as "__q"; a constant used at universe levels l_1 .. l_n gets the suffix "_inst<i>"
where bit j of i is set when l_(j+1) is 0 (lean.ml start_uconv: such a level is SProp); Eq is
LeanImport.Lean.eq and Eq.refl LeanImport.Lean.eq_refl (Lean.v; the import never declares Eq_refl); the recursor C.rec is C_recl or C_indl after the instance
suffix of C (lean.ml declare_ind) when C's group has one recursor, else the default name
(declare_nested_recs).  Applications are printed with "@" (the plugin declares
no implicit arguments), literals below 5000 as Nat numerals, larger ones as LeanImport.Lean.double chains
(lean.ml nat_int_binary), a string literal as the plugin's term of it (lean.ml,
Lean 4.35's Lean.Expr.toCtorIfLit) String.ofList [Char.ofNat n1, ..., Char.ofNat nk], each n the
literal of a code point, the List that of String.ofList's type (List.{0} Char: List_inst1 and its
constructors List_cons_inst1, List_nil_inst1).  Projections and clashing names (the plugin's "fst0")
are not handled: the script stops with an error.  --deps also prints the constants of each NAME's value."""
import json, re, sys, unicodedata

def load(path):
    names, levels, exprs, decls = {0: []}, {0: ('zero',)}, {}, {}
    recs.clear()
    for line in open(path, encoding='utf-8'):
        o = json.loads(line)
        if 'in' in o:
            if 'str' in o:
                names[o['in']] = names[o['str']['pre']] + [o['str']['str']]
            else:
                names[o['in']] = names[o['num']['pre']] + [('num', o['num']['i'])]
        elif 'il' in o:
            k = o['il']
            if 'succ' in o: levels[k] = ('succ', o['succ'])
            elif 'max' in o: levels[k] = ('max',) + tuple(o['max'])
            elif 'imax' in o: levels[k] = ('imax',) + tuple(o['imax'])
            elif 'param' in o: levels[k] = ('param', o['param'])
        elif 'ie' in o:
            exprs[o['ie']] = o
        else:
            for kind in ('thm', 'def', 'axiom', 'opaque'):
                if kind in o:
                    decls[o[kind]['name']] = (kind, o[kind])
            if 'inductive' in o:
                for t in o['inductive']['types'] + o['inductive']['ctors'] + o['inductive']['recs']:
                    decls[t['name']] = ('ind', t)
                t0 = o['inductive']['types'][0]
                # only the recursor of a group with one recursor is C_recl or C_indl (lean.ml declare_ind); the
                # recursors of a nested or mutual group (more than one) have the default name and instance
                # suffix (declare_nested_recs, declare_mutual_schemes)
                if len(o['inductive']['recs']) == 1:
                    for t in o['inductive']['recs']:
                        recs[t['name']] = (t0['name'], len(t0.get('levelParams', [])))
    return names, levels, exprs, decls

recs = {}   # recursor name index -> (index of its inductive type, number of the inductive's levels)

def ascii_of_ident(s):
    out = []
    for ch in s:
        if ord(ch) < 128:
            out.append(ch)
        else:
            out.append('_UU%04x_' % ord(ch))
    return ''.join(out)

CLEAN = [('@', '__at__'), ('?', '__q'), ('!', '__B'), ('#', '__hash')]

def lean_str(comps):
    return '.'.join(str(c[1]) if isinstance(c, tuple) else c for c in comps)

def rocq_name(comps):
    merged = []
    for c in comps:
        if isinstance(c, tuple):
            merged[-1] = merged[-1] + str(c[1]) if merged else str(c[1])
        else:
            merged.append(c)
    comps = merged
    def clean(s):
        s = ascii_of_ident(s)
        for c, r in CLEAN:
            s = s.replace(c, r)
        return s
    return '_'.join(clean(c) for c in comps)

def is_zero(levels, k):
    l = levels[k]
    if l[0] == 'zero': return True
    if l[0] == 'succ': return False
    if l[0] == 'max': return is_zero(levels, l[1]) and is_zero(levels, l[2])
    if l[0] == 'imax': return is_zero(levels, l[2])
    raise SystemExit('level parameter in a constant instance: not handled')

def lit(n):
    if n < 5000:
        return '%d%%Nat' % n
    bits = bin(n)[2:]
    t = 'Nat_zero'
    for b in bits:
        t = '(LeanImport.Lean.double %s)' % t if b == '0' else '(Nat_succ (LeanImport.Lean.double %s))' % t
    return t

# a string literal: the term the plugin builds for it (lean.ml, the String case of the literals; one rule for
# every literal): String.ofList applied to the list of Char.ofNat of each code point, in String.ofList's List
# (List.{0} Char, the plugin's List_inst1), each code point a Nat literal (lit)
STRING_CONSTS = ('String.ofList', 'Char.ofNat', 'List.cons', 'List.nil', 'Char')

def string_lit(s, names=('String_ofList', 'Char_ofNat', 'List_cons_inst1', 'List_nil_inst1', 'Char')):
    # names: the prints of the constants of STRING_CONSTS (lerefl.py prints each by its rules)
    of_list, of_nat, cons, nil, char = names
    t = '(@%s %s)' % (nil, char)
    for ch in reversed(s):
        t = '(@%s %s (@%s %s) %s)' % (cons, char, of_nat, lit(ord(ch)), t)
    return '(@%s %s)' % (of_list, t)

class P:
    def __init__(self, names, levels, exprs, checked):
        self.names, self.levels, self.exprs, self.checked = names, levels, exprs, checked
    def const(self, c):
        comps = self.names[c['name']]
        i = sum(1 << j for j, l in enumerate(c['us']) if self.zero(l))
        if lean_str(comps) in self.checked:
            if i:
                raise SystemExit('checked replacement used at instance %d: not handled' % i)
            return self.checked[lean_str(comps)]
        if c['name'] in recs:
            # lean.ml declare_ind: the recursor of instance k of the inductive C is C[_inst<k>]_recl (motive
            # in Type, Lean instance 2k) and C[_inst<k>]_indl (motive in SProp, 2k+1); when Lean eliminates
            # only into Prop (no motive universe) it is C[_inst<k>]_indl at instance k (the import never
            # declares C_rec_inst<i>)
            ind, nt = recs[c['name']]
            k, suffix = (i >> 1, '_indl' if i & 1 else '_recl') if len(c['us']) > nt else (i, '_indl')
            return rocq_name(self.names[ind]) + ('_inst%d' % k if k else '') + suffix
        if comps == ['Eq']:
            return 'LeanImport.Lean.eq' + ('_inst1' if i else '')
        if comps == ['Eq', 'refl']:
            return 'LeanImport.Lean.eq_refl' + ('_inst1' if i else '')
        base = rocq_name(comps)
        return base + ('_inst%d' % i if i else '')
    def zero(self, k):
        # level k is 0 (lerefl.py overrides it for a universe-polymorphic constant at an instance)
        return is_zero(self.levels, k)
    def pr(self, k, ctx):
        o = self.exprs[k]
        if 'bvar' in o:
            return ctx[-1 - o['bvar']]
        if 'sort' in o:
            return 'SProp' if self.zero(o['sort']) else 'Type'
        if 'const' in o:
            return self.const(o['const'])
        if 'app' in o:
            fn, args = k, []
            while 'app' in self.exprs[fn]:
                args.append(self.exprs[fn]['app']['arg'])
                fn = self.exprs[fn]['app']['fn']
            args.reverse()
            f = self.pr(fn, ctx)
            if 'const' in self.exprs[fn]:
                f = '@' + f
            return '(%s %s)' % (f, ' '.join(self.pr(a, ctx) for a in args))
        for b in ('lam', 'forallE'):
            if b in o:
                d = o[b]
                x = self.fresh(d['name'], ctx)
                ty = self.pr(d['type'], ctx)
                body = self.pr(d['body'], ctx + [x])
                return ('(fun (%s : %s) => %s)' if b == 'lam' else '(forall (%s : %s), %s)') % (x, ty, body)
        if 'letE' in o:
            d = o['letE']
            x = self.fresh(d['name'], ctx)
            return '(let %s : %s := %s in %s)' % (x, self.pr(d['type'], ctx), self.pr(d['value'], ctx),
                                                  self.pr(d['body'], ctx + [x]))
        if 'natVal' in o:
            return lit(int(o['natVal']))
        if 'strVal' in o:
            return string_lit(o['strVal'])
        if 'mdata' in o:
            return self.pr(o['mdata']['expr'], ctx)
        raise SystemExit('not handled: %s' % json.dumps(o)[:200])
    def fresh(self, n, ctx):
        base = 'v_' + rocq_name(self.names.get(n, ['x']) or ['x'])
        base = re.sub(r'[^A-Za-z0-9_\']', '_', base)
        x, i = base, 0
        while x in ctx:
            i += 1
            x = '%s%d' % (base, i)
        return x
    def consts(self, k, acc, seen):
        if k in seen: return
        seen.add(k)
        o = self.exprs[k]
        if 'const' in o:
            acc.add(lean_str(self.names[o['const']['name']]))
        if 'strVal' in o:
            acc.update(STRING_CONSTS)
        for key in ('app', 'lam', 'forallE', 'letE', 'proj', 'mdata'):
            if key in o:
                for v in o[key].values():
                    if isinstance(v, int) and key != 'proj' or (key == 'proj' and v == o[key]['struct']):
                        if v in self.exprs and key + str(v) and not (key in ('lam', 'forallE', 'letE') and v == o[key].get('name')):
                            self.consts(v, acc, seen)

def main():
    args = sys.argv[1:]
    deps = '--deps' in args
    args = [a for a in args if a != '--deps']
    checked = {}
    while '--checked' in args:
        k = args.index('--checked')
        entry = args[k + 1]
        checked[entry.split('=', 1)[0]] = entry.rsplit(':', 1)[1]
        del args[k:k + 2]
    names, levels, exprs, decls = load(args[0])
    byname = {lean_str(v): k for k, v in names.items()}
    p = P(names, levels, exprs, checked)
    for n in args[1:]:
        k = byname.get(n)
        if k is None:
            raise SystemExit('not in the export: ' + n)
        kind, d = decls[k]
        print('(* %s (%s) *)' % (n, kind))
        print(p.pr(d['type'], []))
        if deps and 'value' in d:
            acc = set()
            p.consts(d['value'], acc, set())
            print('(* value constants: %s *)' % ' '.join(sorted(acc)))

if __name__ == '__main__':
    main()
