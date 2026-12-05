#!/usr/bin/env python3
# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Authors: Robert Joseph George
"""The check of c4.sh's numeral abstraction.

    check_c4num.py            the generated files, no Rocq
    check_c4num.py --rocq     also the Ltac on fixture literals (needs rocq, LEAN_IMPORT,
                              COMPCERT_TREE and BRIDGE_BUILD, a compose directory with
                              ImportStep.vo)

The import's `Nat` is unary and writes a numeral of at least 5000 as a chain of `Lean.double`
and `Lean.Nat_succ`, so c4.sh computes the fields of a bridge input by `lazy` at section
variables in place of its binary UInt64 numerals.  It needs one variable per distinct numeral: with one variable, typed at
the first numeral and put in place of every one, the term at RandomSeed9 sample101 (4294967295
beside lean_usize_to_nat's 18446744073709551615) is ill-typed and its `exact` overflows the
stack.  The probe Num<X>.v lists the numerals (`c4_nums`, each once) and
their values (NUMERALS), and c4.sh writes one variable `c<i>`, one numeral `n<i>` and one
substitution `c4_subst<i>` (to the value of `c<i>`) per numeral.

Without --rocq: c4.sh's check_module, run by bash with the compiles and the two Python helpers
stubbed and the probe's output Num<X>.out written by this check, at these cases:

- zero: no binary numeral (`[]`): no variable, the literal itself, NUMERALS `(@nil Z)`;
- one non-maximal numeral (9223372036854775808): `c0` and its substitution;
- two distinct numerals (sample101's 18446744073709551615 and 4294967295, printed over two
  lines): `c0` and `c1`, `n1` the second of `ns`, each substitution with its own value and a
  check that its `Int64.repr` mentions no other variable, `c4_left` at both;
- with:F (ExitSeven's form): `c0 : UInt64`, the function at `c0`, no probe;
- negative: a probe that lists a value twice, and a probe without NUMERALS: the module fails.

With --rocq, a fixture file (the Ltac of c4.sh, extracted from its text) checks the Ltac itself:
`c4_nums`/`c4_bins` at a list with no binary numeral, one non-maximal numeral, the maximal one
repeated (listed once) and two distinct ones (sample101's, each repeated); `c4_abs` at the
instances of the two (no binary numeral left); the generated `c4_subst0`, `c4_subst1` and
`c4_left` of the two-numeral case at a term with `Int64.repr` of each variable; and three
negative cases, each a `Fail`: an `Int64.repr` that mentions both variables, a variable left
outside an `Int64.repr`, and a binary numeral left (only the first abstracted).  The fixture's
NUMERALS lines are parsed by c4.sh's own pipeline.  Exit 0 if every case holds."""
import os, re, subprocess, sys, tempfile

root = os.path.abspath(os.path.join(os.path.dirname(__file__), '..', '..', '..', '..'))
c4 = open(os.path.join(root, 'audit/bridge/frontend/c4.sh')).read()
lines = c4.split('\n')
i0 = next(i for i, l in enumerate(lines) if l.startswith('check_module() {'))
i1 = next(i for i in range(i0, len(lines)) if lines[i] == '}')
check_module = '\n'.join(lines[i0:i1 + 1])
bad = []

def run_module(tmp, spec, probe):
    x = spec.split()[0]
    work = os.path.join(tmp, 'work-' + x)
    os.makedirs(os.path.join(tmp, 'exports', x, 'export'), exist_ok=True)
    os.makedirs(work, exist_ok=True)
    open(os.path.join(tmp, 'exports', x, 'export', x + '.v'), 'w').write('(* export *)\n')
    open(os.path.join(tmp, 'lean.h'), 'w').write('/* lean.h */\n')
    if probe is not None:
        open(os.path.join(work, 'Num%s.out' % x), 'w').write(probe)
    sh = f'''set -eu
work={work}; exports={tmp}/exports; lean_h={tmp}/lean.h; trusted={tmp}/trusted.txt
python3() {{ case "$1" in *typedef_names.py) echo "(* names *)" ;; *check_assumptions.py) echo "x: ok" ;; *) command python3 "$@" ;; esac; }}
compile() {{ [ -f "$work/$1.out" ] || : > "$work/$1.out"; echo "$1.v: ok"; }}
{check_module}
fail=0 skipped=0 outs=""
check_module "$1"
echo "STATUS $fail $skipped"
'''
    r = subprocess.run(['bash', '-c', sh, 'c4num', spec], cwd=root, capture_output=True, text=True)
    cmp = os.path.join(work, 'Compare%s.v' % x)
    return r.stdout + r.stderr, (open(cmp).read() if os.path.exists(cmp) else '')

def need(case, cond, what):
    if not cond:
        bad.append('%s: %s' % (case, what))

def lit(x):
    return '%s Bridge.ImportStep.%s_input Bridge.ImportStep lit:Bridge.ImportStep.%s_input' % (x, x, x)

def probe(text):
    return 'Num.v: ok\n     = ' + text + '\n     : string * list N\n'

M = 18446744073709551615
with tempfile.TemporaryDirectory() as tmp:
    # zero
    log, v = run_module(tmp, lit('Zero'), probe('("NUMERALS", [])'))
    need('zero', 'STATUS 0 0' in log, 'status: ' + log[-300:])
    need('zero', 'Zero: 0 binary UInt64 numerals in the input:' in log, 'no numeral count line')
    need('zero', 'Variable c' not in v and 'c4_abs b' not in v.split('Definition input_with')[1], 'a variable or an abstraction')
    need('zero', '("NUMERALS", (@nil Z))' in v, 'NUMERALS')
    need('zero', 'here no variable: the input has no binary UInt64 numeral' in v, 'docstring')
    need('zero', 'let x := c4_subst' not in v, 'a substitution')
    # one non-maximal
    log, v = run_module(tmp, lit('One'), probe('("NUMERALS", [9223372036854775808%N])'))
    need('one', 'STATUS 0 0' in log, 'status: ' + log[-300:])
    need('one', re.findall(r'^Variable (c\d+)', v, re.M) == ['c0'], 'variables')
    need('one', 'Int64.repr 9223372036854775808%Z' in v and 'Int64.repr 18446744073709551615' not in v, 'value')
    need('one', 'c4_one z c' not in v.split('Ltac c4_subst0')[1].split('Ltac c4_left')[0], 'a two-variable check at one variable')
    need('one', '("NUMERALS", (9223372036854775808%Z :: @nil Z))' in v, 'NUMERALS')
    # two distinct (sample101's), printed over two lines
    log, v2 = run_module(tmp, lit('Two'), 'Num.v: ok\n     = ("NUMERALS",\n        [18446744073709551615%N;\n         4294967295%N])\n     : string * list N\n')
    need('two', 'STATUS 0 0' in log, 'status: ' + log[-300:])
    need('two', 'Two: 2 binary UInt64 numerals in the input: 18446744073709551615 4294967295' in log, 'count line')
    need('two', re.findall(r'^Variable (c\d+)', v2, re.M) == ['c0', 'c1'], 'variables')
    need('two', re.findall(r'^Definition (n\d+) : Lean.Nat', v2, re.M) == ['n0', 'n1'], 'numerals n<i>')
    need('two', 'lazymatch l with cons _ (cons ?t _) => exact t' in v2, 'n1 is the second of ns')
    s0 = v2.split('Ltac c4_subst0')[1].split('Ltac c4_subst1')[0]
    s1 = v2.split('Ltac c4_subst1')[1].split('Ltac c4_left')[0]
    need('two', 'context [c0]' in s0 and 'let o1 := c4_one z c1 in' in s0 and 'Int64.repr %d%%Z' % M in s0, 'c4_subst0')
    need('two', 'context [c1]' in s1 and 'let o0 := c4_one z c0 in' in s1 and 'Int64.repr 4294967295%Z' in s1, 'c4_subst1')
    need('two', 'fail 1 "the variable c0 is left"' in v2 and 'fail 1 "the variable c1 is left"' in v2, 'c4_left')
    need('two', v2.count('let x := c4_subst0 x in let x := c4_subst1 x in let y := c4_left x in exact y') == 4, 'the four fields')
    need('two', v2.split('Definition input_with')[1].split('Definition lean_defs_c')[0].count('c4_abs b') == 2, 'input_with')
    need('two', '("NUMERALS", (%d%%Z :: 4294967295%%Z :: @nil Z))' % M in v2, 'NUMERALS')
    need('two', '[c0] at %d, [c1] at 4294967295' % M in v2, 'docstring values')
    # with:F
    log, v = run_module(tmp, 'Seven Bridge.EntryCompose.entry_input Bridge.EntryCompose with:Bridge.EntryCompose.entry_input_with', None)
    need('with', 'STATUS 0 0' in log, 'status: ' + log[-300:])
    need('with', not os.path.exists(os.path.join(tmp, 'work-Seven', 'NumSeven.v')), 'a probe at with:')
    need('with', re.findall(r'^Variable (c\d+) : Bridge.ImportStep.UInt64\.', v, re.M) == ['c0'], 'variable')
    need('with', 'Bridge.EntryCompose.entry_input_with c0.' in v and 'Int64.repr %d%%Z' % M in v, 'input_with and value')
    # negative: a value twice, no NUMERALS
    log, v = run_module(tmp, lit('Dup'), probe('("NUMERALS", [4294967295%N; 4294967295%N])'))
    need('dup', 'STATUS 1 0' in log and 'lists the value 4294967295 twice' in log, 'not refused: ' + log[-300:])
    log, v = run_module(tmp, lit('None'), 'Num.v: ok\n')
    need('none', 'STATUS 1 0' in log and 'prints no NUMERALS' in log, 'not refused: ' + log[-300:])

    if '--rocq' in sys.argv[1:]:
        def chain(n):
            return 'Lean.Nat_zero' if n == 0 else ('(Lean.double %s)' % chain(n // 2) if n % 2 == 0 else '(Lean.Nat_succ %s)' % chain(n - 1))
        def unary(n):
            return 'Lean.Nat_zero' if n == 0 else '(Lean.Nat_succ %s)' % unary(n - 1)
        def u(nat):
            return '(Bridge.ImportStep.OfNat_ofNat_inst1 Bridge.ImportStep.UInt64 %s (Bridge.ImportStep.UInt64_instOfNat %s))' % (nat, nat)
        ltac = re.search(r'\n  num_ltac="\n(.*?)"\n', c4, re.S).group(1)
        num_v = re.search(r'cat > "\$work/Num\$x.v" <<EOV\n(.*?)\nEOV\n', c4, re.S).group(1)
        bins = num_v[num_v.index('(** The value of each numeral'):num_v.index('Definition values')]
        one = re.search(r'^Ltac c4_one .*$', c4, re.M).group(0)
        defs2 = v2[v2.index('Definition ns : list Lean.Nat'):v2.index('Section Numeral.')]
        vars2 = v2[v2.index('Section Numeral.') + len('Section Numeral.'):v2.index('Definition input_with')]
        with2 = v2.split('Definition input_with : Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_ProgramInput :=\n  ')[1].split('.\nDefinition lean_defs_c')[0]
        subst2 = v2[v2.index('Ltac c4_subst0'):v2.index('Definition lean_defs : defs')]
        cm, c32 = chain(M), chain(4294967295)
        lits = {
            'zero': '[%s; %s]' % (u(unary(7)), u(unary(9))),
            'one': '[%s; %s]' % (u(chain(9223372036854775808)), u(unary(3))),
            'rep': '[%s; %s; %s]' % (u(cm), u(unary(5)), u(cm)),
            'two': '[%s; %s; %s; %s]' % (u(cm), u(c32), u(cm), u(c32)),
        }
        want = {'zero': [], 'one': [9223372036854775808], 'rep': [M], 'two': [M, 4294967295]}
        f = ['(* Generated by audit/bridge/certify/tests/check_c4num.py --rocq. *)',
             'From Stdlib Require Import List NArith ZArith String.',
             'From compcert Require Import Integers.',
             'From LeanImport Require Lean.', 'Require Bridge.ImportStep.',
             'Import ListNotations.', 'Open Scope string_scope.', 'Set Printing Width 160.', ltac, bins, one]
        for k, t in lits.items():
            f.append('Definition %s_lit : list Bridge.ImportStep.UInt64 := %s.' % (k, t))
            f.append('Definition %s_vals : list N := ltac:(let b := eval red in %s_lit in let l := c4_nums b in let v := c4_bins l in exact v).' % (k, k))
            f.append('Eval vm_compute in ("NUMERALS", %s_vals).' % k)
            f.append('Lemma %s_vals_eq : %s_vals = %s. Proof. vm_compute. reflexivity. Qed.' % (
                k, k, '[%s]' % '; '.join('%d%%N' % n for n in want[k]) if want[k] else '@nil N'))
        f.append(defs2.replace('eval red in Bridge.ImportStep.Two_input', 'eval red in two_lit'))
        f.append('Section Two.' + vars2)
        f.append('Definition two_with : list Bridge.ImportStep.UInt64 :=\n  %s.' % with2.replace('Bridge.ImportStep.Two_input', 'two_lit'))
        f.append('Lemma two_with_eq : two_with = [OfNat_ofNat c0; OfNat_ofNat c1; OfNat_ofNat c0; OfNat_ofNat c1].'
                 .replace('OfNat_ofNat c0', '(Bridge.ImportStep.OfNat_ofNat_inst1 Bridge.ImportStep.UInt64 %s c0)' % cm)
                 .replace('OfNat_ofNat c1', '(Bridge.ImportStep.OfNat_ofNat_inst1 Bridge.ImportStep.UInt64 %s c1)' % c32)
                 + '\nProof. reflexivity. Qed.')
        first = with2.split('\n    let t := eval cbv delta [n1]')[0]
        rest = with2[with2.index('\n    match b with'):]
        f.append('Fail Definition two_left : list Bridge.ImportStep.UInt64 :=\n  %s.' % (first + rest).replace('Bridge.ImportStep.Two_input', 'two_lit'))
        f.append('End Two.')
        f.append('Section Subst.\nVariables c0 c1 : Bridge.ImportStep.UInt64.\nVariable h : Bridge.ImportStep.UInt64 -> Z.\n' + subst2)
        f.append('Definition t_c : list Int64.int := [Int64.repr (h c0); Int64.repr (h c1); Int64.repr (h c0); Int64.repr 7].')
        f.append('Definition t_v : list Int64.int :=\n  ltac:(let x := eval cbv delta [t_c] in t_c in let x := c4_subst0 x in let x := c4_subst1 x in let y := c4_left x in exact y).')
        f.append('Lemma t_v_eq : t_v = [Int64.repr %d%%Z; Int64.repr 4294967295%%Z; Int64.repr %d%%Z; Int64.repr 7].\nProof. reflexivity. Qed.' % (M, M))
        f.append('Fail Definition t_two : list Int64.int :=\n  ltac:(let x := constr:([Int64.repr (h c0 + h c1)]) in let x := c4_subst0 x in exact x).')
        f.append('Fail Definition t_left : list Z :=\n  ltac:(let x := constr:([h c0; 1%Z]) in let x := c4_subst0 x in let x := c4_subst1 x in let y := c4_left x in exact y).')
        f.append('End Subst.')
        d = os.environ.get('C4NUM_DIR') or tmp
        os.makedirs(d, exist_ok=True)
        open(os.path.join(d, 'C4Num.v'), 'w').write('\n'.join(f) + '\n')
        plugin, tree, bridge = os.environ['LEAN_IMPORT'], os.environ['COMPCERT_TREE'], os.path.abspath(os.environ['BRIDGE_BUILD'])
        inc = ['-Q', plugin + '/src', 'LeanImport', '-I', plugin + '/src', '-R', bridge, 'Bridge']
        for sub in 'lib common x86_64 x86 backend cfrontend driver cparser export'.split():
            inc += ['-R', '%s/%s' % (tree, sub), 'compcert.' + sub]
        inc += ['-R', tree + '/flocq', 'Flocq', '-R', tree + '/MenhirLib', 'MenhirLib']
        r = subprocess.run(['rocq', 'compile', '-w', '-all'] + inc + ['C4Num.v'], cwd=d, capture_output=True, text=True)
        out = r.stdout + r.stderr
        open(os.path.join(d, 'C4Num.out'), 'w').write(out)
        need('rocq', r.returncode == 0, 'C4Num.v does not compile (see %s/C4Num.out): %s' % (d, out[-600:]))
        # c4.sh's own pipeline on each NUMERALS line of the fixture's output
        blocks = re.findall(r'"NUMERALS".*?: string', out, re.S)
        got = [[int(n) for n in re.findall(r'([0-9][0-9]*)%N', b)] for b in blocks]
        need('rocq', got == [want[k] for k in lits], 'NUMERALS %s, expected %s' % (got, [want[k] for k in lits]))
        for m in ['an Int64.repr mentions two numerals', 'the variable c0 is left', 'a binary UInt64 numeral of the input is left']:
            if 'has indeed failed' in out:
                need('rocq', m in out, 'the Fail message "%s" is not in the output' % m)
        print('check_c4num: rocq: C4Num.v exit %d, NUMERALS %s, Fail messages %s' % (
            r.returncode, got, 'printed' if 'has indeed failed' in out else 'not printed'))

if bad:
    print('\n'.join('check_c4num: FAIL: ' + b for b in bad))
    sys.exit(1)
print('check_c4num: ok (zero, one non-maximal, two distinct, with:F, a value twice, no NUMERALS%s)'
      % (', and the Ltac on fixtures' if '--rocq' in sys.argv[1:] else ''))
