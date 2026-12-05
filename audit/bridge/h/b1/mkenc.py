#!/usr/bin/env python3
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
"""mkenc.py SRC.v OUT.v ROOT...: encoders into the binary twins, read off the twins'
decoders.  For every twin type X__B that the decoders of the ROOT types reach (ROOT: a decoder name without
`dec__`, e.g. LeanCodegen_EmitC_Program_HeaderBoundary), OUT gets

    enc__X PARAMS : forall x : X PARAMS, Specif.sig (fun y : X__B PARAMS => Logic.eq (dec__X PARAMS y) x)

(a Fixpoint where the decoder is one, mutual where the decoder is mutual), so `proj1_sig (enc__X x)` is a twin of x
and `proj2_sig (enc__X x)` is its relation, for every x.  Each encoder is a match on the unary value, one branch per
constructor, built from the decoder's branch for the twin constructor: each argument of the decoded constructor is
one of these forms of the twin field v (the twin generator writes no other), each with its inverse:
    v                                  (the same type)            no change
    (HB1.Lit.lit v)                    (Nat as N)                 B1E_lit
    (dec__Y P.. v)                     (a twin type)              enc__Y P..
    (List_inst1__map A B F v), and Option_inst1__map, Array_inst1__map, Prod_inst3__map: B1E_list, B1E_option,
                                       B1E_array, B1E_prod of the inverse of F's body
A branch takes each field's inverse, `exist b e` with `e : Logic.eq (D b) v`, and gives `exist _ (C__B b..) P`:
the twin is the twin constructor over the inverses' twins, so `proj1_sig (enc__X x)` computes to a twin constructor
for every closed x (the proofs inside it are proofs: the proof fields of Fin and String, whose types name an
earlier field, are transported along that field's e).  P is the relation: one match per field, `e as h in
Logic.eq _ z` (the fields whose types name that field generalized over it), then `eq_refl`: the decoder of the twin
constructor is the decoded constructor by computation.  No axiom, no tactic.  The cost of `proj1_sig (enc__X x)` is
unary in each number of x: B1E_lit is `N_of_Nat`.
The prelude (B1E_inv and the five inverses) is fixed text of this script; the header repeats SRC's `Local Strategy`
lines.  Prints one line per type.
What SRC defines already is not repeated (G1's closures define B1E_inv, B1E_lit
and enc__Fin, enc__BitVec, enc__UInt32 and enc__Char), by two rules:
(a) the prelude and table Definitions, the fixed text of PRELUDE and TABLE (B1E_inv, B1E_id, B1E_lit, B1E_list,
    B1E_option, B1E_array, B1E_prod and B1E_table): one that SRC defines is dropped from the output after a check that
    SRC's Definition is the same sentence up to whitespace (drop_defined; exit 1 otherwise).  These eight are the only
    definitions whose bodies this script compares;
(b) the encoders enc__X: one that SRC or a --have file defines (a line `Definition`, `Fixpoint` or `with` enc__X) counts
    as one an earlier output has and is matched by NAME only.  Its body and its type are not compared with what this
    script would write, and it is used as it is.  Its type (after the parameters, forall x : X, @Specif.sig X__B
    (fun y : X__B => Logic.eq (dec__X y) x), B1E_inv's shape) states all that a use needs (for every value, a twin
    that decodes to it), so any body of that type serves; one of another type fails where the output uses it, when
    the output is compiled, not here.  A group of mutual encoders that is defined in part stops with exit 1."""
import re, sys

PRELUDE = r"""
(** The inverse of a decoder: for every value, a twin and the proof that it decodes to the value. *)
Definition B1E_inv (A B : Type) (f : A -> B) : Type := forall b : B, @Specif.sig A (fun a : A => Logic.eq (f a) b).

Definition B1E_id (A : Type) : B1E_inv A A (fun z : A => z) :=
  fun b : A => @Specif.exist A (fun a : A => Logic.eq a b) b Logic.eq_refl.

Definition B1E_lit : B1E_inv BinNums.N Nat HB1.Lit.lit :=
  fun b : Nat => @Specif.exist BinNums.N (fun a : BinNums.N => Logic.eq (HB1.Lit.lit a) b) (N_of_Nat b) (HB1.Lit.lit_N_of_Nat b).

Definition B1E_list (A B : Type) (f : A -> B) (i : B1E_inv A B f) : B1E_inv (@List_inst1 A) (@List_inst1 B) (List_inst1__map A B f) :=
  fix go (l : @List_inst1 B) : @Specif.sig (@List_inst1 A) (fun a : @List_inst1 A => Logic.eq (List_inst1__map A B f a) l) :=
  match l as l0 return @Specif.sig (@List_inst1 A) (fun a : @List_inst1 A => Logic.eq (List_inst1__map A B f a) l0) with
  | @List_nil_inst1 _ => @Specif.exist (@List_inst1 A) (fun a : @List_inst1 A => Logic.eq (List_inst1__map A B f a) (@List_nil_inst1 B)) (@List_nil_inst1 A) Logic.eq_refl
  | @List_cons_inst1 _ h t =>
      match i h, go t with
      | @Specif.exist _ _ a e, @Specif.exist _ _ r er =>
          @Specif.exist (@List_inst1 A) (fun a0 : @List_inst1 A => Logic.eq (List_inst1__map A B f a0) (@List_cons_inst1 B h t))
            (@List_cons_inst1 A a r) (Logic.f_equal2 (@List_cons_inst1 B) e er)
      end
  end.

Definition B1E_option (A B : Type) (f : A -> B) (i : B1E_inv A B f) : B1E_inv (@Option_inst1 A) (@Option_inst1 B) (Option_inst1__map A B f) :=
  fun o : @Option_inst1 B =>
  match o as o0 return @Specif.sig (@Option_inst1 A) (fun a : @Option_inst1 A => Logic.eq (Option_inst1__map A B f a) o0) with
  | @Option_none_inst1 _ => @Specif.exist (@Option_inst1 A) (fun a : @Option_inst1 A => Logic.eq (Option_inst1__map A B f a) (@Option_none_inst1 B)) (@Option_none_inst1 A) Logic.eq_refl
  | @Option_some_inst1 _ h =>
      match i h with
      | @Specif.exist _ _ a e =>
          @Specif.exist (@Option_inst1 A) (fun a0 : @Option_inst1 A => Logic.eq (Option_inst1__map A B f a0) (@Option_some_inst1 B h))
            (@Option_some_inst1 A a) (Logic.f_equal (@Option_some_inst1 B) e)
      end
  end.

Definition B1E_array (A B : Type) (f : A -> B) (i : B1E_inv A B f) : B1E_inv (@Array_inst1 A) (@Array_inst1 B) (Array_inst1__map A B f) :=
  fun x : @Array_inst1 B =>
  match x as x0 return @Specif.sig (@Array_inst1 A) (fun a : @Array_inst1 A => Logic.eq (Array_inst1__map A B f a) x0) with
  | @Array_mk_inst1 _ l =>
      match B1E_list A B f i l with
      | @Specif.exist _ _ a e =>
          @Specif.exist (@Array_inst1 A) (fun a0 : @Array_inst1 A => Logic.eq (Array_inst1__map A B f a0) (@Array_mk_inst1 B l))
            (@Array_mk_inst1 A a) (Logic.f_equal (@Array_mk_inst1 B) e)
      end
  end.

Definition B1E_prod (A0 B0 : Type) (f0 : A0 -> B0) (i0 : B1E_inv A0 B0 f0) (A1 B1 : Type) (f1 : A1 -> B1) (i1 : B1E_inv A1 B1 f1) :
    B1E_inv (@Prod_inst3 A0 A1) (@Prod_inst3 B0 B1) (Prod_inst3__map A0 B0 f0 A1 B1 f1) :=
  fun p : @Prod_inst3 B0 B1 =>
  match p as p0 return @Specif.sig (@Prod_inst3 A0 A1) (fun a : @Prod_inst3 A0 A1 => Logic.eq (Prod_inst3__map A0 B0 f0 A1 B1 f1 a) p0) with
  | @Prod_mk_inst3 _ _ h0 h1 =>
      match i0 h0, i1 h1 with
      | @Specif.exist _ _ a0 e0, @Specif.exist _ _ a1 e1 =>
          @Specif.exist (@Prod_inst3 A0 A1) (fun a : @Prod_inst3 A0 A1 => Logic.eq (Prod_inst3__map A0 B0 f0 A1 B1 f1 a) (@Prod_mk_inst3 B0 B1 h0 h1))
            (@Prod_mk_inst3 A0 A1 a0 a1) (Logic.f_equal2 (@Prod_mk_inst3 B0 B1) e0 e1)
      end
  end.
"""

TABLE = r"""
Definition B1E_table (A0 B0 : Type) (f0 : A0 -> B0) (i0 : B1E_inv A0 B0 f0) (A1 B1 : Type) (f1 : A1 -> B1) (i1 : B1E_inv A1 B1 f1) :
    B1E_inv (@LeanCodegen_EndToEnd_Table A0 A1) (@LeanCodegen_EndToEnd_Table B0 B1) (LeanCodegen_EndToEnd_Table__map A0 B0 f0 A1 B1 f1) :=
  fun x : @LeanCodegen_EndToEnd_Table B0 B1 =>
  match x as x0 return @Specif.sig (@LeanCodegen_EndToEnd_Table A0 A1) (fun a : @LeanCodegen_EndToEnd_Table A0 A1 => Logic.eq (LeanCodegen_EndToEnd_Table__map A0 B0 f0 A1 B1 f1 a) x0) with
  | @LeanCodegen_EndToEnd_Table_mk _ _ l d =>
      match B1E_list (@Prod_inst3 A0 A1) (@Prod_inst3 B0 B1) (Prod_inst3__map A0 B0 f0 A1 B1 f1) (B1E_prod A0 B0 f0 i0 A1 B1 f1 i1) l, i1 d with
      | @Specif.exist _ _ a e, @Specif.exist _ _ b eb =>
          @Specif.exist (@LeanCodegen_EndToEnd_Table A0 A1) (fun a0 : @LeanCodegen_EndToEnd_Table A0 A1 => Logic.eq (LeanCodegen_EndToEnd_Table__map A0 B0 f0 A1 B1 f1 a0) (@LeanCodegen_EndToEnd_Table_mk B0 B1 l d))
            (@LeanCodegen_EndToEnd_Table_mk A0 A1 a b) (Logic.f_equal2 (@LeanCodegen_EndToEnd_Table_mk B0 B1) e eb)
      end
  end.
"""

def atoms(s):
    """the top-level atoms of s: tokens and balanced parenthesized groups"""
    out, i, n = [], 0, len(s)
    while i < n:
        c = s[i]
        if c.isspace(): i += 1; continue
        if c == '(':
            d, j = 0, i
            while j < n:
                if s[j] == '(': d += 1
                elif s[j] == ')':
                    d -= 1
                    if d == 0: break
                j += 1
            if d: raise ValueError("unbalanced: " + s[:200])
            out.append(s[i:j + 1]); i = j + 1
        else:
            j = i
            while j < n and not s[j].isspace() and s[j] not in '()': j += 1
            out.append(s[i:j]); i = j
    return out

def unparen(e):
    e = e.strip()
    while e.startswith('(') and e.endswith(')') and atoms(e) == [e]: e = e[1:-1].strip()
    return e

USED = set()  # the optional prelude parts that the output uses
MAPS = {'List_inst1__map': 'B1E_list', 'Option_inst1__map': 'B1E_option', 'Array_inst1__map': 'B1E_array'}

def inv(e, var):
    """the inverse of the decoding expression e of var, or None when e is var"""
    e = unparen(e)
    if e == var: return None
    a = atoms(e)
    h = a[0]
    if h == 'HB1.Lit.lit' and a[1:] == [var]: return 'B1E_lit'
    if h.startswith('dec__') and a[-1] == var:
        return '(' + ' '.join(['enc__' + h[5:]] + a[1:-1]) + ')' if len(a) > 2 else 'enc__' + h[5:]
    if h in MAPS and len(a) == 5 and a[4] == var:
        return '(%s %s %s %s %s)' % (MAPS[h], a[1], a[2], a[3], invf(a[3]))
    if h == 'LeanCodegen_EndToEnd_Table__map' and len(a) == 8 and a[7] == var:
        USED.add('table')
        return '(B1E_table %s %s %s %s %s %s %s %s)' % (a[1], a[2], a[3], invf(a[3]), a[4], a[5], a[6], invf(a[6]))
    if h == 'Prod_inst3__map' and len(a) == 8 and a[7] == var:
        return '(B1E_prod %s %s %s %s %s %s %s %s)' % (a[1], a[2], a[3], invf(a[3]), a[4], a[5], a[6], invf(a[6]))
    raise ValueError("no inverse for the form %r of %s" % (e[:300], var))

def invf(F):
    m = re.match(r'fun (\w+)(?: : (.*?))? => (.*)$', unparen(F), re.S)
    if not m: raise ValueError("not a fun: %r" % F[:200])
    r = inv(m.group(3), m.group(1))
    return r if r else '(B1E_id _)'

def tok_sub(s, mp):
    if not mp: return s
    pat = re.compile(r"(?<![\w.'])(" + "|".join(re.escape(k) for k in sorted(mp, key=len, reverse=True)) + r")(?![\w.'])")
    return pat.sub(lambda m: mp[m.group(1)], s)

def binders(s):
    """[(name, type)] of a 'forall (a : T) (b : U), R' constructor type, and R"""
    s = s.strip()
    if not s.startswith('forall '): return [], s
    s = s[len('forall '):]
    out = []
    while True:
        s = s.lstrip()
        if s.startswith(','): return out, s[1:].strip()
        g = atoms(s)[0]
        m = re.match(r'\((\S+) : (.*)\)$', g, re.S)
        if not m: raise ValueError("binder %r" % g[:200])
        out.append((m.group(1), m.group(2).strip())); s = s[len(g):]

def parse(text, roots, src, tool='mkenc'):
    """The twin constructors, their decoders, their order and groups, and the decoders that ROOTs reach"""
    blocks = re.split(r'\nGoal Logic\.True\. idtac "MARK [^"]*"\. Abort\.\n', text)
    # twin inductives: constructor -> [(field, twin type)]
    ctors = {}
    for b in blocks:
        if not re.search(r'^Inductive ', b, re.M): continue
        for line in b.split('\n'):
            m = re.match(r'\| (\S+__B) : (.*?)\.?$', line.strip())
            if m: ctors[m.group(1)] = binders(m.group(2))[0]
    # decoders: name -> (kind, params text, param names, twin type, unary type, branches, group id)
    decs, order, groups = {}, [], {}
    for gi, b in enumerate(blocks):
        mb = re.search(r'^(Definition|Fixpoint) dec__', b, re.M)
        if not mb: continue
        b = b[mb.start():]
        parts = re.split(r'\n(?=with dec__)', b)
        for p in parts:
            lines = p.split('\n')
            m = re.match(r'(Definition|Fixpoint|with) dec__(\S+) +(.*?)\(x : ([^()]*)\) *(\{struct x\} )?: (.*?) :=$', lines[0].strip())
            if not m: continue
            name = m.group(2); ptext = m.group(3).strip()
            pnames = [re.match(r'\((\S+) :', g).group(1) for g in atoms(ptext)] if ptext else []
            br = []
            for l in lines[1:]:
                mm = re.match(r'\| @(\S+__B)((?: \S+)*?) => (.*)$', l.strip())
                if mm: br.append((mm.group(1), mm.group(2).split(), mm.group(3)))
            kind = 'Fixpoint' if b.startswith('Fixpoint') else 'Definition'
            decs[name] = dict(kind=kind, ptext=ptext, pnames=pnames, tw=m.group(4).strip(), un=m.group(6).strip(), br=br, g=gi)
            order.append(name); groups.setdefault(gi, []).append(name)
    # closure of the roots over the decoders' references
    need, todo = set(), list(roots)
    while todo:
        n = todo.pop()
        if n in need: continue
        if n not in decs: raise SystemExit(tool + ": no decoder dec__%s in %s" % (n, src))
        need.add(n)
        for g in groups[decs[n]['g']]:
            if g not in need: todo.append(g)
        for _, _, rhs in decs[n]['br']:
            for r in re.findall(r'\bdec__(\S+?)(?=[\s)])', rhs):
                if r not in need: todo.append(r)
    return ctors, decs, order, groups, need

def drop_defined(pre, text, srcname):
    """pre (PRELUDE or TABLE) without the Definitions that SRC's text has, each after a check that SRC's is the same
    sentence up to whitespace (exit 1 if not); returns (the rest, the dropped names).  The script's only body
    comparison (rule (a) of the module docstring): the encoders that SRC defines are matched by name, in main."""
    keep, dropped = [], []
    for b in pre.split('\n\n'):
        m = re.search(r'^Definition (\S+) ', b, re.M)
        if not m: keep.append(b); continue
        n = m.group(1); hits = [h.start() for h in re.finditer(r'^Definition %s ' % re.escape(n), text, re.M)]
        if not hits: keep.append(b); continue
        nd = ' '.join(b[m.start():].split())  # the Definition sentence, which ends the block
        ns = ' '.join(text[hits[0]:hits[0] + 2 * len(b) + 200].split())
        if len(hits) > 1 or not nd.endswith('.') or not (ns == nd or ns.startswith(nd + ' ')):
            raise SystemExit("mkenc: %s defines %s %s, not as this script's prelude does; nothing written" % (
                srcname, n, 'more than once' if len(hits) > 1 else 'otherwise'))
        dropped.append(n)
    rest = '\n\n'.join(keep)
    return (rest if rest.startswith('\n') or not rest else '\n' + rest), dropped

def main():
    args = sys.argv[1:]; have = []
    while args and args[0] == '--have':
        # --have LIB=FILE: FILE (an earlier output of this script, Required as LIB) defines some encoders already:
        # they are not repeated, and the output Requires LIB
        lib, f = args[1].split('=', 1); have.append((lib, open(f).read())); args = args[2:]
    src, outp, roots = args[0], args[1], args[2:]
    text = open(src).read()
    srcname = src.split('/')[-1]
    had = {}  # encoder name -> where it is defined already (SRC first, then the --have files)
    # rule (b) of the module docstring: matched by name only; the body and the type of SRC's or the --have
    # file's encoder are not compared (a use of another type fails at the output's compilation)
    for k in re.findall(r'^(?:Definition|Fixpoint|with) (enc__\S+)', text, re.M): had.setdefault(k, 'defined in %s' % srcname)
    for _, t in have:
        for k in re.findall(r'^(?:Definition|Fixpoint|with) (enc__\S+)', t, re.M): had.setdefault(k, 'in ' + ' '.join(l for l, _ in have))
    ctors, decs, order, groups, need = parse(text, roots, src)
    out = []
    done_g = set()
    for n in order:
        if n not in need or decs[n]['g'] in done_g: continue
        done_g.add(decs[n]['g'])
        grp = groups[decs[n]['g']]
        if all('enc__' + k in had for k in grp):
            print("mkenc: enc__%s (%s)" % (' enc__'.join(grp), '; '.join(sorted(set(had['enc__' + k] for k in grp))))); continue
        if any('enc__' + k in had for k in grp): raise SystemExit("mkenc: group %s is split by --have" % grp)
        bodies = []
        for k in grp:
            d = decs[k]
            TB = d['tw']; TBp = '(%s)' % TB if ' ' in TB else TB
            DEC = ('(dec__%s %s)' % (k, ' '.join(d['pnames']))) if d['pnames'] else 'dec__' + k
            sig = lambda target: '@Specif.sig %s (fun y : %s => Logic.eq (%s y) %s)' % (TBp, TB, DEC, target)
            brs = []
            for tc, pats, rhs in d['br']:
                np_ = sum(1 for x in pats if x == '_'); fv = [x for x in pats if x != '_']
                fts = ctors[tc]
                assert [f for f, _ in fts] == fv, (tc, fts, fv)
                ra = atoms(rhs); head = ra[0]; nf = len(fv)
                pars = ra[1:len(ra) - nf]; Ds = ra[len(ra) - nf:]
                uc = head  # '@C'
                invs = [inv(D, v) for D, v in zip(Ds, fv)]
                # the unary type of each field that names an earlier field: its twin type with each earlier
                # field's decoding replaced by the field
                dep = {}
                for k2, (v, T) in enumerate(fts):
                    names = [w for w in fv[:k2] if re.search(r"(?<![\w.'])" + re.escape(w) + r"(?![\w.'])", T)]
                    if not names: continue
                    if invs[k2] is not None: raise ValueError("%s: field %s names %s and is not decoded as itself" % (tc, v, names))
                    U = T
                    for j in range(k2):
                        if invs[j] is not None: U = U.replace(unparen(Ds[j]), fv[j]).replace(Ds[j], fv[j])
                    dep[v] = (U, names)
                ivs = [j for j in range(nf) if invs[j] is not None]
                # proof fields (dep) may name earlier proof fields (all of them SProp): w depends on the twin field
                # k when its type names fv[k] or a proof field that depends on k
                pfs = [w for w in fv if w in dep]
                def depends(w, k, memo={}):
                    key = (tc, w, k)
                    if key not in memo:
                        memo[key] = fv[k] in dep[w][1] or any(q in dep and depends(q, k) for q in dep[w][1])
                    return memo[key]
                def pclos(w):
                    # the proof fields that w's type names, directly or through another proof field, in field order
                    acc, todo = set(), [q for q in dep[w][1] if q in dep]
                    while todo:
                        q = todo.pop()
                        if q in acc: continue
                        acc.add(q); todo.extend(r for r in dep[q][1] if r in dep)
                    return [q for q in pfs if q in acc]
                Dsb = {}
                for j in ivs:
                    s_ = tok_sub(Ds[j], {fv[j]: 'b_' + fv[j]})
                    Dsb[j] = s_ if s_.startswith('(') else '(%s)' % s_
                def tr(w, k, E, arg, pre, post):
                    # the transport of the proof field w along E : Logic.eq (D b_k) v_k (fields before k already
                    # transported, fields after k not yet); pre/post: the values of the earlier proof fields before
                    # and after this step.  The earlier proof fields that depend on k are generalized (G): in the
                    # branch, F is applied to their values after the step (any two proofs of an SProp are convertible)
                    U, names = dep[w]
                    G = [q for q in pclos(w) if depends(q, k)]
                    def mp(stage, gen):
                        m = {}
                        for j in ivs:
                            if j < k: m[fv[j]] = Dsb[j]
                            elif j == k: m[fv[j]] = 'zz' if stage == 'dom' else Dsb[j]
                        for q in pfs:
                            if q == w: break
                            m[q] = ('gq_' + q) if (gen and q in G) else (pre[q] if stage == 'dom' else post[q])
                        return m
                    if not G:
                        dom, cod = mp('dom', False), mp('cod', False)
                        return ('(match %s in Logic.eq _ zz return (%s) -> (%s) with Logic.eq_refl => fun t : (%s) => t end) %s'
                                % (E, tok_sub(U, dom), tok_sub(U, cod), tok_sub(U, cod), arg))
                    def tele(stage):
                        m = mp(stage, True)
                        return 'forall %s, (%s)' % (' '.join('(gq_%s : %s)' % (q, tok_sub(dep[q][0], m)) for q in G), tok_sub(U, m))
                    return ('(match %s in Logic.eq _ zz return (%s) -> (%s) with Logic.eq_refl => fun F : (%s) => F %s end) (fun %s => %s)'
                            % (E, tele('dom'), tok_sub(U, mp('cod', False)), tele('cod'), ' '.join(post[q] for q in G),
                               ' '.join('gq_' + q for q in G), arg))
                def value(i, h, cur):
                    # the twin at proof step i (before step i's match: e_k for k > i, h for k = i)
                    # (a proof field that names another proof field: each transported value is let-bound, so that
                    # the types of the later transports name it, not its text)
                    nest = any(q in dep for w in pfs for q in dep[w][1])
                    vals = {w: cur.get(w, w) for w in pfs}; lets = []
                    for k in ivs:
                        if k < i: continue
                        new = {}
                        for w in pfs:
                            if not depends(w, k): new[w] = vals[w]; continue
                            t = tr(w, k, h if k == i else 'e_' + fv[k], vals[w], vals, new)
                            if nest:
                                nm = 't%d_%s' % (k, w); lets.append('let %s := %s in ' % (nm, t)); new[w] = nm
                            else: new[w] = '(%s)' % t
                        vals = new
                    args = []
                    for j in range(nf):
                        w = fv[j]
                        if invs[j] is not None: args.append('b_' + w); continue
                        args.append(vals[w] if w in dep else w)
                    return '(%s%s)' % (''.join(lets), ' '.join(['@' + tc] + d['pnames'] + args))
                def proof(p, cur):
                    if p == len(ivs): return 'Logic.eq_refl'
                    i = ivs[p]; v = fv[i]; z, h = 'z_' + v, 'h_' + v
                    ds = [w for w in pfs if depends(w, i)]
                    gmap = {w: 'g%d_%s' % (i, w) for w in ds}
                    cur2 = dict(cur); cur2.update(gmap)
                    gb = []
                    for w in ds:
                        mp = {}
                        for j in ivs:
                            if fv[j] in dep[w][1] and j < i: mp[fv[j]] = Dsb[j]
                        mp[v] = z
                        for q in pfs:
                            if q == w: break
                            mp[q] = cur2.get(q, q)
                        gb.append('(%s : %s)' % (gmap[w], tok_sub(dep[w][0], mp)))
                    tgt = []
                    for j in range(nf):
                        w = fv[j]
                        if invs[j] is not None: tgt.append(Dsb[j] if j < i else (z if j == i else w))
                        else: tgt.append(cur2.get(w, w))
                    ret = ('forall %s, ' % ' '.join(gb) if gb else '') + 'Logic.eq (%s %s) (%s)' % (
                        DEC, value(i, h, cur2), ' '.join([uc] + pars + tgt))
                    lam = ('fun %s => ' % ' '.join(gmap[w] for w in ds)) if ds else ''
                    app = (' ' + ' '.join(cur.get(w, w) for w in ds)) if ds else ''
                    return ('((match e_%s as %s in Logic.eq _ %s return %s with Logic.eq_refl => %s%s end)%s)'
                            % (v, h, z, ret, lam, proof(p + 1, cur2), app))
                body = '@Specif.exist _ _ %s %s' % (value(-1, None, {}), proof(0, {}))
                for j in reversed(ivs):
                    body = 'match %s %s with @Specif.exist _ _ b_%s e_%s => %s end' % (invs[j], fv[j], fv[j], fv[j], body)
                brs.append('  | @%s %s => %s' % (uc[1:], ' '.join(['_'] * np_ + fv), body))
            hdr = '%s (x : %s)%s : %s :=' % ('enc__' + k + ((' ' + d['ptext']) if d['ptext'] else ''), d['un'],
                                           ' {struct x}' if d['kind'] == 'Fixpoint' else '', sig('x'))
            body = '%s\n  match x as x0 return %s with\n%s\n  end' % (hdr, sig('x0'), '\n'.join(brs))
            bodies.append(body)
            print("mkenc: enc__%s (%s, %d constructors)" % (k, d['kind'], len(d['br'])))
        kw = 'Fixpoint' if decs[grp[0]]['kind'] == 'Fixpoint' else 'Definition'
        out.append(kw + ' ' + '\nwith '.join(bodies) + '.\n')
    hdr = ("(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)\n(* Generated by audit/bridge/h/b1/mkenc.py from %s (roots: %s%s); do not edit. *)\n" % (
           src.split('/')[-1], ' '.join(roots), ''.join('; the encoders of %s not repeated' % l for l, _ in have)) +
           "From LeanImport Require Import Lean.\nFrom Stdlib Require Import NArith.\nRequire Import HB1.Lit.\n"
           "Require Import HRow.H1.\nRequire Import HB1.BoxT19.\n%sLocal Close Scope lean_scope.\nUnset Primitive Projections.\n"
           "Unset Asymmetric Patterns.\n" % (''.join('Require Import %s.\n' % l for l, _ in have),))
    # the source's own strategy lines (its header, before its first definition): the same conversion order
    hdr += ''.join(l + '\n' for l in text[:text.find('\nDefinition ')].split('\n') if l.startswith('Local Strategy '))
    pre = '' if have else PRELUDE  # (an earlier output has the fixed prelude)
    if 'table' in USED and not any('Definition B1E_table ' in t for _, t in have): pre += TABLE
    # rule (a): the prelude and table Definitions that SRC defines, compared up to whitespace, then dropped
    pre, dropped = drop_defined(pre, text, srcname) if pre else ('', [])
    if dropped: print("mkenc: %s defined in %s (the same text up to whitespace), not repeated" % (' '.join(dropped), srcname))
    open(outp, 'w').write(hdr + pre + '\n' + '\n'.join(out))
    print("mkenc: %d types, %d groups -> %s" % (len(need), len(done_g), outp))

if __name__ == '__main__':
    main()
