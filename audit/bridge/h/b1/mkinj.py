#!/usr/bin/env python3
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
"""mkinj.py [--have LIB=FILE]... SRC.v OUT.v ROOT...: the injectivity of
the twins' decoders, one theorem per decoder family, read off the decoders that mkenc.py reads (its parser: mkenc.parse).
For every twin type X__B that the decoders of the ROOT types reach (ROOT: a decoder name without `dec__`), OUT gets

    dec_inj__X PARAMS (x : X__B PARAMS) : forall y : X__B PARAMS, Logic.eq (dec__X PARAMS x) (dec__X PARAMS y) -> Logic.eq x y

(a Fixpoint on x where the decoder is one, mutual where the decoder is mutual).  Each theorem is a match on x and then
on y, one branch per twin constructor:
  - two different twin constructors decode to two different constructors of the unary type: the branch is
    `False_rect` of a match on the equation (the twins' decoders map each twin constructor to its own unary constructor);
  - the same twin constructor: the equation of each field's decoding is the equation's image under the projection of
    that field (`f_equal`), and each field form (the forms mkenc.py inverts) has its injectivity:
        v                      (the same type)       the projection itself
        (HB1.Lit.lit v)        (Nat as N)            HB1.Lit.lit_inj
        (dec__Y P.. v)         (a twin type)         dec_inj__Y P..
        List_inst1__map, Option_inst1__map, Array_inst1__map, Prod_inst3__map and LeanCodegen_EndToEnd_Table__map
                               of F                  B1I_list, B1I_option, B1I_array, B1I_prod, B1I_table of the
                                                     injectivity of F's body
    then `subst` of the y-side fields and `eq_refl`.  The proof fields (the fields whose twin type is one of SRC's
    `: SProp` definitions) are not projected: after the substitution the two sides differ only in them, and any two
    proofs of an SProp are convertible.
The recursive calls are on the x-side fields (subterms of x), directly or through the prelude's B1I_list (a fix on the
x-side list), so the guard condition holds as it does for mkenc.py's encoders.  No axiom; the only tactics are
`pose proof`, `subst` and `exact` inside each same-constructor branch.  The prelude (B1I_id, B1I_list, B1I_option,
B1I_array, B1I_prod, B1I_table and B1I_enc_dec: an encoder's twin of a decoded twin is that twin) is fixed text of this
script; with --have it is not repeated (an earlier output has it).  Prints one line per type."""
import re, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from mkenc import atoms, unparen, parse

PRELUDE = r"""
(** The injectivity of a decoder [f]. *)
Definition B1I_id (A : Type) : forall a b : A, Logic.eq a b -> Logic.eq a b := fun (a b : A) (e : Logic.eq a b) => e.

Definition B1I_list (A B : Type) (f : A -> B) (i : forall a b : A, Logic.eq (f a) (f b) -> Logic.eq a b) :
    forall l1 l2 : @List_inst1 A, Logic.eq (List_inst1__map A B f l1) (List_inst1__map A B f l2) -> Logic.eq l1 l2 :=
  fix go (l1 : @List_inst1 A) : forall l2 : @List_inst1 A, Logic.eq (List_inst1__map A B f l1) (List_inst1__map A B f l2) -> Logic.eq l1 l2 :=
  match l1 as k1 return forall l2 : @List_inst1 A, Logic.eq (List_inst1__map A B f k1) (List_inst1__map A B f l2) -> Logic.eq k1 l2 with
  | @List_nil_inst1 _ => fun l2 : @List_inst1 A =>
      match l2 as k2 return Logic.eq (List_inst1__map A B f (@List_nil_inst1 A)) (List_inst1__map A B f k2) -> Logic.eq (@List_nil_inst1 A) k2 with
      | @List_nil_inst1 _ => fun _ => Logic.eq_refl
      | @List_cons_inst1 _ h2 t2 => fun H =>
          Logic.False_rect _ (match H in Logic.eq _ z return (match z with @List_nil_inst1 _ => Logic.True | @List_cons_inst1 _ _ _ => Logic.False end) with Logic.eq_refl => Logic.I end)
      end
  | @List_cons_inst1 _ h1 t1 => fun l2 : @List_inst1 A =>
      match l2 as k2 return Logic.eq (List_inst1__map A B f (@List_cons_inst1 A h1 t1)) (List_inst1__map A B f k2) -> Logic.eq (@List_cons_inst1 A h1 t1) k2 with
      | @List_nil_inst1 _ => fun H =>
          Logic.False_rect _ (match H in Logic.eq _ z return (match z with @List_nil_inst1 _ => Logic.False | @List_cons_inst1 _ _ _ => Logic.True end) with Logic.eq_refl => Logic.I end)
      | @List_cons_inst1 _ h2 t2 => fun H =>
          Logic.f_equal2 (@List_cons_inst1 A)
            (i h1 h2 (Logic.f_equal (fun l : @List_inst1 B => match l with @List_cons_inst1 _ u _ => u | @List_nil_inst1 _ => f h1 end) H))
            (go t1 t2 (Logic.f_equal (fun l : @List_inst1 B => match l with @List_cons_inst1 _ _ r => r | @List_nil_inst1 _ => List_inst1__map A B f t1 end) H))
      end
  end.

Definition B1I_option (A B : Type) (f : A -> B) (i : forall a b : A, Logic.eq (f a) (f b) -> Logic.eq a b) :
    forall o1 o2 : @Option_inst1 A, Logic.eq (Option_inst1__map A B f o1) (Option_inst1__map A B f o2) -> Logic.eq o1 o2 :=
  fun o1 o2 : @Option_inst1 A =>
  match o1 as k1, o2 as k2 return Logic.eq (Option_inst1__map A B f k1) (Option_inst1__map A B f k2) -> Logic.eq k1 k2 with
  | @Option_none_inst1 _, @Option_none_inst1 _ => fun _ => Logic.eq_refl
  | @Option_some_inst1 _ a1, @Option_some_inst1 _ a2 => fun H =>
      Logic.f_equal (@Option_some_inst1 A)
        (i a1 a2 (Logic.f_equal (fun o : @Option_inst1 B => match o with @Option_some_inst1 _ u => u | @Option_none_inst1 _ => f a1 end) H))
  | @Option_none_inst1 _, @Option_some_inst1 _ _ => fun H =>
      Logic.False_rect _ (match H in Logic.eq _ z return (match z with @Option_none_inst1 _ => Logic.True | @Option_some_inst1 _ _ => Logic.False end) with Logic.eq_refl => Logic.I end)
  | @Option_some_inst1 _ _, @Option_none_inst1 _ => fun H =>
      Logic.False_rect _ (match H in Logic.eq _ z return (match z with @Option_none_inst1 _ => Logic.False | @Option_some_inst1 _ _ => Logic.True end) with Logic.eq_refl => Logic.I end)
  end.

Definition B1I_array (A B : Type) (f : A -> B) (i : forall a b : A, Logic.eq (f a) (f b) -> Logic.eq a b) :
    forall x1 x2 : @Array_inst1 A, Logic.eq (Array_inst1__map A B f x1) (Array_inst1__map A B f x2) -> Logic.eq x1 x2 :=
  fun x1 x2 : @Array_inst1 A =>
  match x1 as k1, x2 as k2 return Logic.eq (Array_inst1__map A B f k1) (Array_inst1__map A B f k2) -> Logic.eq k1 k2 with
  | @Array_mk_inst1 _ l1, @Array_mk_inst1 _ l2 => fun H =>
      Logic.f_equal (@Array_mk_inst1 A)
        (B1I_list A B f i l1 l2 (Logic.f_equal (fun a : @Array_inst1 B => match a with @Array_mk_inst1 _ l => l end) H))
  end.

Definition B1I_prod (A0 B0 : Type) (f0 : A0 -> B0) (i0 : forall a b : A0, Logic.eq (f0 a) (f0 b) -> Logic.eq a b)
    (A1 B1 : Type) (f1 : A1 -> B1) (i1 : forall a b : A1, Logic.eq (f1 a) (f1 b) -> Logic.eq a b) :
    forall p1 p2 : @Prod_inst3 A0 A1, Logic.eq (Prod_inst3__map A0 B0 f0 A1 B1 f1 p1) (Prod_inst3__map A0 B0 f0 A1 B1 f1 p2) -> Logic.eq p1 p2 :=
  fun p1 p2 : @Prod_inst3 A0 A1 =>
  match p1 as k1, p2 as k2 return Logic.eq (Prod_inst3__map A0 B0 f0 A1 B1 f1 k1) (Prod_inst3__map A0 B0 f0 A1 B1 f1 k2) -> Logic.eq k1 k2 with
  | @Prod_mk_inst3 _ _ u1 v1, @Prod_mk_inst3 _ _ u2 v2 => fun H =>
      Logic.f_equal2 (@Prod_mk_inst3 A0 A1)
        (i0 u1 u2 (Logic.f_equal (fun p : @Prod_inst3 B0 B1 => match p with @Prod_mk_inst3 _ _ u _ => u end) H))
        (i1 v1 v2 (Logic.f_equal (fun p : @Prod_inst3 B0 B1 => match p with @Prod_mk_inst3 _ _ _ v => v end) H))
  end.

(** The twin that an encoder gives for a decoded twin is that twin (for mkenc.py's encoders: [e := enc__X]). *)
Lemma B1I_enc_dec (A B : Type) (f : A -> B) (i : forall a b : A, Logic.eq (f a) (f b) -> Logic.eq a b)
    (e : forall b : B, @Specif.sig A (fun a : A => Logic.eq (f a) b)) (y : A) :
  Logic.eq (Specif.proj1_sig (e (f y))) y.
Proof. exact (i _ _ (Specif.proj2_sig (e (f y)))). Qed.
"""

TABLE = r"""
Definition B1I_table (A0 B0 : Type) (f0 : A0 -> B0) (i0 : forall a b : A0, Logic.eq (f0 a) (f0 b) -> Logic.eq a b)
    (A1 B1 : Type) (f1 : A1 -> B1) (i1 : forall a b : A1, Logic.eq (f1 a) (f1 b) -> Logic.eq a b) :
    forall t1 t2 : @LeanCodegen_EndToEnd_Table A0 A1,
    Logic.eq (LeanCodegen_EndToEnd_Table__map A0 B0 f0 A1 B1 f1 t1) (LeanCodegen_EndToEnd_Table__map A0 B0 f0 A1 B1 f1 t2) -> Logic.eq t1 t2 :=
  fun t1 t2 : @LeanCodegen_EndToEnd_Table A0 A1 =>
  match t1 as k1, t2 as k2 return Logic.eq (LeanCodegen_EndToEnd_Table__map A0 B0 f0 A1 B1 f1 k1) (LeanCodegen_EndToEnd_Table__map A0 B0 f0 A1 B1 f1 k2) -> Logic.eq k1 k2 with
  | @LeanCodegen_EndToEnd_Table_mk _ _ l1 d1, @LeanCodegen_EndToEnd_Table_mk _ _ l2 d2 => fun H =>
      Logic.f_equal2 (@LeanCodegen_EndToEnd_Table_mk A0 A1)
        (B1I_list (@Prod_inst3 A0 A1) (@Prod_inst3 B0 B1) (Prod_inst3__map A0 B0 f0 A1 B1 f1) (B1I_prod A0 B0 f0 i0 A1 B1 f1 i1) l1 l2
           (Logic.f_equal (fun t : @LeanCodegen_EndToEnd_Table B0 B1 => match t with @LeanCodegen_EndToEnd_Table_mk _ _ l _ => l end) H))
        (i1 d1 d2 (Logic.f_equal (fun t : @LeanCodegen_EndToEnd_Table B0 B1 => match t with @LeanCodegen_EndToEnd_Table_mk _ _ _ d => d end) H))
  end.
"""

USED = set()
MAPS = {'List_inst1__map': 'B1I_list', 'Option_inst1__map': 'B1I_option', 'Array_inst1__map': 'B1I_array'}

def invi(e, var):
    """the injectivity (forall a b, D a = D b -> a = b) of the decoding expression e of var, or None when e is var"""
    e = unparen(e)
    if e == var: return None
    a = atoms(e)
    h = a[0]
    if h == 'HB1.Lit.lit' and a[1:] == [var]: return 'HB1.Lit.lit_inj'
    if h.startswith('dec__') and a[-1] == var:
        return '(' + ' '.join(['dec_inj__' + h[5:]] + a[1:-1]) + ')' if len(a) > 2 else 'dec_inj__' + h[5:]
    if h in MAPS and len(a) == 5 and a[4] == var:
        return '(%s %s %s %s %s)' % (MAPS[h], a[1], a[2], a[3], invif(a[3]))
    if h == 'LeanCodegen_EndToEnd_Table__map' and len(a) == 8 and a[7] == var:
        USED.add('table')
        return '(B1I_table %s %s %s %s %s %s %s %s)' % (a[1], a[2], a[3], invif(a[3]), a[4], a[5], a[6], invif(a[6]))
    if h == 'Prod_inst3__map' and len(a) == 8 and a[7] == var:
        return '(B1I_prod %s %s %s %s %s %s %s %s)' % (a[1], a[2], a[3], invif(a[3]), a[4], a[5], a[6], invif(a[6]))
    raise ValueError("no injectivity for the form %r of %s" % (e[:300], var))

def invif(F):
    m = re.match(r'fun (\w+)(?: : (.*?))? => (.*)$', unparen(F), re.S)
    if not m: raise ValueError("not a fun: %r" % F[:200])
    r = invi(m.group(3), m.group(1))
    return r if r else '(B1I_id _)'

def main():
    args = sys.argv[1:]; have = []
    while args and args[0] == '--have':
        # --have LIB=FILE: FILE (an earlier output of this script, Required as LIB) proves some theorems already:
        # they are not repeated, and the output Requires LIB
        lib, f = args[1].split('=', 1); have.append((lib, open(f).read())); args = args[2:]
    if len(args) < 3: raise SystemExit("usage: " + __doc__.split("\n\n", 1)[0])
    src, outp, roots = args[0], args[1], args[2:]
    text = open(src).read()
    had = set()
    for _, t in have: had.update(re.findall(r'^(?:Definition|Fixpoint|with) (dec_inj__\S+)', t, re.M))
    sprop = set(re.findall(r'^Definition (\S+) .*: SProp :=$', text, re.M))
    ctors, decs, order, groups, need = parse(text, roots, src, 'mkinj')
    out, done_g, nth = [], set(), 0
    for n in order:
        if n not in need or decs[n]['g'] in done_g: continue
        done_g.add(decs[n]['g'])
        grp = groups[decs[n]['g']]
        if all('dec_inj__' + k in had for k in grp):
            print("mkinj: dec_inj__%s (in %s)" % (' dec_inj__'.join(grp), ' '.join(l for l, _ in have))); continue
        if any('dec_inj__' + k in had for k in grp): raise SystemExit("mkinj: group %s is split by --have" % grp)
        bodies = []
        for k in grp:
            d = decs[k]
            TB = d['tw']; UN = d['un']
            DEC = ('(dec__%s %s)' % (k, ' '.join(d['pnames']))) if d['pnames'] else 'dec__' + k
            many = len(d['br']) > 1
            brs = []
            for tc, pats, rhs in d['br']:
                np_ = sum(1 for x in pats if x == '_'); fv = [x for x in pats if x != '_']
                fts = ctors[tc]
                assert [f for f, _ in fts] == fv, (tc, fts, fv)
                ra = atoms(rhs); head = ra[0]; nf = len(fv)
                if not head.startswith('@'): raise ValueError("%s: decoded value %r is not @C" % (tc, rhs[:200]))
                pars = ra[1:len(ra) - nf]; Ds = ra[len(ra) - nf:]
                na = len(pars) + nf
                yv = ['y_' + v for v in fv]
                xc = '(%s)' % ' '.join(['@' + tc] + d['pnames'] + fv)
                yc = '(%s)' % ' '.join(['@' + tc] + d['pnames'] + yv)
                steps, subs = [], []
                for j, (v, T) in enumerate(fts):
                    th = atoms(unparen(T))[0] if unparen(T) else ''
                    if th in sprop:
                        if unparen(Ds[j]) != v: raise ValueError("%s: proof field %s is decoded as %r" % (tc, v, Ds[j]))
                        continue
                    if any(re.search(r"(?<![\w.'])" + re.escape(w) + r"(?![\w.'])", T) for w in fv[:j]):
                        raise ValueError("%s: field %s names an earlier field and is not a proof field" % (tc, v))
                    pp = ' '.join(['@' + head[1:]] + ['_'] * len(pars) + [('z_%d' % j if i == j else '_') for i in range(nf)])
                    Dx = Ds[j]
                    Dy = re.sub(r"(?<![\w.'])" + re.escape(v) + r"(?![\w.'])", 'y_' + v, Dx)
                    proj = '(fun t : %s => match t with %s => z_%d%s end)' % (UN, pp, j, (' | _ => %s' % Dx) if many else '')
                    I = invi(Dx, v)
                    eqn = '(Logic.f_equal %s H : Logic.eq %s %s)' % (proj, Dx if Dx.startswith('(') or ' ' not in Dx else '(%s)' % Dx,
                                                                     Dy if Dy.startswith('(') or ' ' not in Dy else '(%s)' % Dy)
                    steps.append('pose proof %s as E_%d' % (('(%s %s y_%s %s)' % (I, v, v, eqn)) if I else eqn, j))
                    subs.append('y_' + v)
                if steps:
                    diag = 'fun H => ltac:(%s; subst %s; exact Logic.eq_refl)' % ('; '.join(steps), ' '.join(subs))
                else:
                    diag = 'fun H => Logic.eq_refl'
                ypat = '@%s %s' % (tc, ' '.join(['_'] * np_ + yv))
                ybrs = ['      | %s => %s' % (ypat.strip(), diag)]
                if many:
                    hp = ' '.join(['@' + head[1:]] + ['_'] * na)
                    ybrs.append('      | _ => fun H => Logic.False_rect _ (match H in Logic.eq _ z return (match z with %s => Logic.True | _ => Logic.False end) with Logic.eq_refl => Logic.I end)' % hp)
                xpat = '@%s %s' % (tc, ' '.join(['_'] * np_ + fv))
                brs.append('  | %s => fun y : %s =>\n      match y as y0 return Logic.eq (%s %s) (%s y0) -> Logic.eq %s y0 with\n%s\n      end'
                           % (xpat.strip(), TB, DEC, xc, DEC, xc, '\n'.join(ybrs)))
                _ = yc
            ret = 'forall y : %s, Logic.eq (%s %s) (%s y) -> Logic.eq %s y'
            hdr = '%s (x : %s)%s : %s :=' % ('dec_inj__' + k + ((' ' + d['ptext']) if d['ptext'] else ''), TB,
                                           ' {struct x}' if d['kind'] == 'Fixpoint' else '', ret % (TB, DEC, 'x', DEC, 'x'))
            body = '%s\n  match x as x0 return %s with\n%s\n  end' % (hdr, ret % (TB, DEC, 'x0', DEC, 'x0'), '\n'.join(brs))
            bodies.append(body); nth += 1
            print("mkinj: dec_inj__%s (%s, %d constructors)" % (k, d['kind'], len(d['br'])))
        kw = 'Fixpoint' if decs[grp[0]]['kind'] == 'Fixpoint' else 'Definition'
        out.append(kw + ' ' + '\nwith '.join(bodies) + '.\n')
    hdr = ("(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)\n(* Generated by audit/bridge/h/b1/mkinj.py from %s (roots: %s%s); do not edit. *)\n" % (
           src.split('/')[-1], ' '.join(roots), ''.join('; the theorems of %s not repeated' % l for l, _ in have)) +
           "From LeanImport Require Import Lean.\nFrom Stdlib Require Import NArith.\nRequire Import HB1.Lit.\n"
           "Require Import HRow.H1.\nRequire Import HB1.BoxT19.\n%sLocal Close Scope lean_scope.\nUnset Primitive Projections.\n"
           "Unset Asymmetric Patterns.\n" % (''.join('Require Import %s.\n' % l for l, _ in have),))
    hdr += ''.join(l + '\n' for l in text[:text.find('\nDefinition ')].split('\n') if l.startswith('Local Strategy '))
    pre = '' if have else PRELUDE
    if 'table' in USED and not any('Definition B1I_table ' in t for _, t in have): pre += TABLE
    open(outp, 'w').write(hdr + pre + '\n' + '\n'.join(out))
    print("mkinj: %d types, %d groups, %d theorems -> %s" % (len(need), len(done_g), nth, outp))

if __name__ == '__main__':
    main()
