#!/usr/bin/env python3
# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Authors: Robert Joseph George
"""The check of c5.sh's chain lemma at large UInt64 literals (no
Rocq).

    check_c5chain.py

rocq-lean-import brings a Lean numeral in as a chain of `Lean.double` and `Lean.Nat_succ`, and its
`Lean.N_of_Nat` goes through Rocq's unary `nat` (`N.of_nat (nat_of_Nat n)`), so a `lazy` that
unfolds `Bridge.Expr.uint64_of_lean` computes a UInt64 literal of the entry program in unary: at
LeanCodegenTest.Corpus.Random.sample00 (`if x0 then 18446744073709551615 else 1`) the full `lazy`
of the chain lemma ran 682 s, reached 13.0 GiB and was stopped (batch B).  Now the plain
`<t>_chain` stops `lazy` short of `uint64_of_lean`, Lean's `UInt64.ofNat` and
`Lean.double`, rewrites with `Memory.uint64_ofNat_match` and, once for each numeral (`bin_lits`),
with `N_of_Nat_double` and `Expr.N_of_Nat_succ`, and decides the rest by `vm_compute`.  At its
table adm (C5_ADM=1) that `lazy` overflowed the stack at BridgeWide.pick's entry (Char.ofNat's
bounds are binary numerals too), so the C5_ADM=1 form computes the entry program once at
variables in place of its binary UInt64 numerals (c4's numeral abstraction, as kernel-checked
lemmas).  The form is general: the probe
Num<id>.v lists the numerals (`c5_u64_nums`, each once) and their values (NUMERALS), and c5.sh
writes one numeral `k<i>`, one variable `c<i>`, one integer `zc<i>` and one equation `<t>_k<i>`
(`uint64_of_lean k<i> = Int64.repr <value>`) per numeral; an input with no such numeral takes the
plain chain proof at the table adm.

On the files that c5.sh generates for a row (its lines from the row's tag to the end of the
Entry heredoc, run by sh with compile_row and c4.py stubbed, and at C5_ADM=1 with the probe's
output Num<id>.out written by this check), for each of these cases:

- plain: no C5_ADM;
- C5_ADM=1 with no binary numeral (zero), with one non-maximal numeral (2^63 =
  9223372036854775808), with the maximal one (18446744073709551615), with a repeated one (the
  probe lists it once; `c5_abs` abstracts each occurrence), with two distinct numerals
  (18446744073709551615 and 9223372036854775808), with two others (5000, the smallest binary
  numeral, and 4294967296), and the probe's output printed over two lines;

this checks that

- the generated code (without comments) has no `Admitted`, `admit`, `Axiom`, `Parameter` or
  `Conjecture`, and every number of at least 5000 in it is one of the case's values (so no
  constant of another row is in the generator);
- `N_of_Nat_double` is stated as below and proved (Qed), and `Ltac bin_lits` (a rewrite with
  `N_of_Nat_double` and `Bridge.Expr.N_of_Nat_succ` at each `Lean.N_of_Nat ?n`) is defined, both
  after `From LeanImport Require Lean.` and before `<t>_chain`;
- the plain form's proof of `<t>_chain` (plain, and C5_ADM=1 with no numeral, at
  `entry_chain_adm_b adm`) is, sentence by sentence: `unfold` of the chain, one `lazy` with c5's
  strategy list (`Integers.Int64.repr` transparent) and `-[...]` naming at least
  `Bridge.Expr.uint64_of_lean`, `Bridge.ImportStep.UInt64_ofNat` and `Lean.double`, then `rewrite
  ?Bridge.Memory.uint64_ofNat_match`, `bin_lits`, `vm_compute`, `reflexivity`, closed by `Qed`;
  its diagnostics are at `FrontendEntry.entry_program entry`, and the file has no numeral block;
- every form has exactly two diagnostics, ENTRY_DIFF and ENTRY_MAIN_ONLY in that order, and no
  ENTRY_CHAIN Eval (a full `lazy` of the chain computed a binary Lean numeral of
  the entry program in unary, over 600 s at Random sample00 and RandomSeed9 sample101; the
  kernel-checked `<t>_chain` proves the chain, and c5.sh calls c4.py entry only after the Entry
  file compiled);
- the C5_ADM=1 form at m >= 1 numerals v0 .. v(m-1) states, in this order and each closed by
  `Qed` (or a Definition by Ltac as written): `ks` (`c5_u64_nums` of the input), `k<i>` (the
  i-th element of `ks`) for each i, `ks_eq : ks = [k0; ...]` (reflexivity), `input_at (c0 ... :
  UInt64)` (each `k<i>` abstracted by `c5_abs` at `c<i>`, in order, then a `fail` when a binary
  UInt64 numeral is left), `input_eq` (the entry's input is `input_at k0 ...`, reflexivity),
  `Section Numeral` at `Variables c0 ...`, `cq_c`, `cq_ok` (lazy), `zc<i>` for each i, `cq_z (z0
  ... : int64)` (each `Int64.repr zc<i>` abstracted at `z<i>`, then a `fail` for each `c<i>` left),
  `cq_c_z` (reflexivity), `End Numeral`, `zc_u<i>` (lazy) for each i, `uint64_ofNat_k`
  (`Memory.uint64_ofNat_match`), `u64_at` (`uint64_of_lean d = z -> forall c, c = d ->
  uint64_of_lean c = z`), `<t>_k<i> : uint64_of_lean k<i> = Int64.repr v<i>` for each i (by
  `unfold k<i>`, `rewrite uint64_ofNat_k`, `bin_lits`, a check that no Lean numeral is left,
  `reflexivity`), and `<t>_program : entry_program entry = OK (cq_z (Int64.repr v0) ...)` by
  `unfold`, `rewrite input_eq, cq_ok, cq_c_z`, then for each i in order `rewrite zc_u<i>,
  (u64_at _ _ <t>_k<i>) by reflexivity` (the numeral's equation at the pattern `uint64_of_lean
  ?c`, never a rewrite at the closed `uint64_of_lean k<i>`), and `reflexivity`; `<t>_chain` is
  `unfold FrontendEntry.entry_chain_adm_b`, `rewrite <t>_program`, `vm_compute`, `reflexivity`;
  the main_void lemma and the two diagnostics are at `cq_z` at the values; no `lazy -[...]`
  short of `Lean.double` or `uint64_of_lean`;
- the probe Num<id>.v defines `c5_next_u64`, `c5_abs` (`pattern`, every occurrence), and
  `c5_u64_nums`, which abstracts each numeral it finds before its next search (so a repeated
  literal is listed once), `c5_bin` (`Lean.Nat_zero`, `Lean.double`, `Lean.Nat_succ`) and `values`
  (`c5_bins` of `c5_u64_nums` of the input), and prints `("NUMERALS", values)` by `vm_compute`;
- the two lemmas it rewrites with are those of the Bridge sources: `uint64_ofNat_match` in
  rocq/Memory.v (`uint64_of_lean (L.UInt64_ofNat n) = Int64.repr (Z.of_N (Lean.N_of_Nat n))`) and
  `N_of_Nat_succ` in rocq/Expr.v;
- a probe output that lists a value twice (repeated), and one without NUMERALS, end c5.sh with
  exit 1 and a FAIL line and no Entry file;
- c4.py entry at synthetic Entry<id>.out files: with no ENTRY_CHAIN line and an EMPTY
  Entry .vo beside the .out, the chain is ASSUMED (c4.py does not check the .vo's
  provenance, so the summary says `chain_b assumed (compiled earlier: the <t>_chain lemma of
  Entry<id>.v ...)`, a pair defined differently is credited to Skip.check_norm "if the chain
  holds (assumed, compiled earlier)", the composite tables are "assumed (compiled earlier)", and
  no line says `chain_b true`; exit 0, or 1 at an identifier E_all does not define); with no
  ENTRY_CHAIN line and no .vo, exit 2; an older .out with `("ENTRY_CHAIN", Some false)` leaves the pair and the
  chain (exit 1), and one with `Some true` passes (exit 0).

Negative cases (each a change of c5.sh's text that must fail): the plain chain proof
(`$lazy_eq.` then `reflexivity.`), `Lean.double` left out of the `-[...]` list, no `bin_lits.`
step, no `Ltac bin_lits`, `Admitted` for the chain's `Qed`, and at C5_ADM=1: the plain form's
`lazy` chain proof at m >= 1, the diagnostics at `entry_program entry`, `<t>_program` without the
numerals' equations, the closed rewrite with `<t>_k<i>`, one value hardcoded in
`<t>_k<i>`, the duplicate guard removed, an ENTRY_CHAIN Eval put back, a refusal of an input with no numeral, the
plain proof not taken at no numeral, no leftover check in `input_at` or in `cq_z`, and a probe
that searches again without abstracting what it found.  The Rocq side (the pick row's Entry file
compiled, and a test of the probe and the rewrites at synthetic inputs) is a separate Rocq job.  Exit 1 with the first failure.
"""

import os
import re
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..'))
C5 = os.path.join(ROOT, 'audit', 'bridge', 'frontend', 'c5.sh')
MEMORY = os.path.join(ROOT, 'audit', 'bridge', 'rocq', 'Memory.v')
EXPR = os.path.join(ROOT, 'audit', 'bridge', 'rocq', 'Expr.v')
BLOCKED = ['Bridge.Expr.uint64_of_lean', 'Bridge.ImportStep.UInt64_ofNat', 'Lean.double']
DOUBLE = ('Lemma N_of_Nat_double (n : Lean.Nat) : '
          'Lean.N_of_Nat (Lean.double n) = (2 * Lean.N_of_Nat n)%N.')
# sample00's row of batch B: the row whose chain needed the binary rewrite
ROW = {'x': 'Certify1_sample00Wrap', 'f': 'LeanCodegenTest.Corpus.Random.sample00',
       'const': 'BridgeCertifyEntry.Certify1_sample00', 'word': '1'}
MAX, P63 = '18446744073709551615', '9223372036854775808'
# (name, C5_ADM=1, the probe's values or None for no probe output, the probe output's form)
CASES = [
    ('plain', False, None, 'one'),
    ('C5_ADM=1, no binary numeral', True, [], 'one'),
    ('C5_ADM=1, one non-maximal numeral (2^63)', True, [P63], 'one'),
    ('C5_ADM=1, the maximal numeral', True, [MAX], 'one'),
    # a literal at two places: c5_u64_nums lists it once and c5_abs (`pattern`) abstracts every
    # occurrence, so the Entry text is that of its one value (the kernel side)
    ('C5_ADM=1, a repeated numeral (listed once)', True, [P63], 'one'),
    ('C5_ADM=1, two distinct numerals', True, [MAX, P63], 'one'),
    ('C5_ADM=1, two other numerals', True, ['5000', '4294967296'], 'one'),
    ('C5_ADM=1, two numerals printed over two lines', True, [P63, MAX], 'two'),
]
# (name, the probe's output; c5.sh must end with exit 1 and this FAIL text, no Entry file)
REFUSED = [
    ('C5_ADM=1, a value listed twice (repeated)', '     = ("NUMERALS", [%s%%N; %s%%N])\n     : string * list N\n' % (P63, P63),
     'lists the value %s twice' % P63),
    ('C5_ADM=1, no NUMERALS in the probe output', 'Error: the probe failed\n', 'prints no NUMERALS'),
]


class Fail(Exception):
    pass


def code(text):
    """`text` without its Rocq comments (nested `(* ... *)`)."""
    out, depth, i = [], 0, 0
    while i < len(text):
        if text.startswith('(*', i):
            depth, i = depth + 1, i + 2
        elif depth and text.startswith('*)', i):
            depth, i = depth - 1, i + 2
        else:
            if not depth:
                out.append(text[i])
            i += 1
    return ''.join(out)


def sentences(text):
    """The sentences of Rocq code: each up to a `.` followed by a blank or the end."""
    return [' '.join(s.split()) for s in re.split(r'\.(?=\s|$)', text) if s.strip()]


def generator(c5):
    """c5.sh's lines from `tag=${lower}_$fid` to the end of the Entry heredoc."""
    lines = c5.split('\n')
    start = [i for i, l in enumerate(lines) if l.startswith('tag=${lower}_$fid')]
    if len(start) != 1:
        raise Fail('c5.sh has %d lines tag=${lower}_$fid, not one' % len(start))
    heads = [i for i, l in enumerate(lines) if i > start[0] and l.startswith('cat > "$work/Entry$rowid.v" <<EOV')]
    if not heads:
        raise Fail('c5.sh has no Entry heredoc after the row tag')
    ends = [i for i, l in enumerate(lines) if i > heads[0] and l == 'EOV']
    if not ends:
        raise Fail('the Entry heredoc of c5.sh has no end')
    return '\n'.join(lines[start[0]:ends[0] + 1]) + '\n'


def num_out(values, form):
    """The probe's output (rocq's print of `Eval vm_compute in ("NUMERALS", values)`)."""
    items = ['%s%%N' % v for v in values]
    if form == 'two' and len(items) > 1:
        return '     = ("NUMERALS",\n       [%s;\n        %s])\n     : string * list N\n' % ('; '.join(items[:-1]), items[-1])
    return '     = ("NUMERALS", [%s])\n     : string * list N\n' % '; '.join(items)


def render(c5, adm, probe):
    """c5.sh's text run for ROW (C5_ADM=1 when `adm`, the probe printing `probe`): (exit code,
    output, Entry file's text or None, Num file's text or None, the row's tag)."""
    x, f = ROW['x'], ROW['f']
    fid = re.sub(r'[^A-Za-z0-9_]', '_', f)
    rowid = x + '_' + fid
    with tempfile.TemporaryDirectory() as work:
        env = {'PATH': os.environ.get('PATH', '/usr/bin:/bin'), 'x': x, 'f': f, 'fid': fid,
               'rowid': rowid, 'lower': x[0].lower() + x[1:], 'const': ROW['const'],
               'entry': ROW['const'].replace('.', '_'), 'word': ROW['word'], 'work': work,
               'table': 'audit/bridge/certify/entries.txt', 'p': 'c5 ' + x + ' ' + f}
        if adm:
            env['C5_ADM'] = '1'
            with open(os.path.join(work, 'Num' + rowid + '.out'), 'w') as h:
                h.write(probe)
        # compile_row passes (the probe's output is the file above); c4.py noext exits 2 (E_rn
        # reaches externals: the C5_ADM=1 form)
        script = ('set -eu\nfail=0\ncompile_row() { return 0; }\npython3() { return 2; }\n'
                  + generator(c5))
        r = subprocess.run(['sh', '-c', script], env=env, cwd=work, capture_output=True, text=True)
        texts = []
        for kind in ('Entry', 'Num'):
            path = os.path.join(work, kind + rowid + '.v')
            texts.append(open(path).read() if os.path.isfile(path) else None)
        return (r.returncode, r.stdout + r.stderr, texts[0], texts[1],
                x[0].lower() + x[1:] + '_' + fid)


def check_bridge():
    with open(MEMORY) as h:
        mem = ' '.join(code(h.read()).split())
    if 'Lemma uint64_ofNat_match (n : Lean.Nat) : uint64_of_lean (L.UInt64_ofNat n) = Int64.repr (Z.of_N (Lean.N_of_Nat n)).' not in mem:
        raise Fail('rocq/Memory.v has no uint64_ofNat_match at uint64_of_lean (L.UInt64_ofNat n) = Int64.repr (Z.of_N (Lean.N_of_Nat n))')
    with open(EXPR) as h:
        ex = ' '.join(code(h.read()).split())
    if 'Lemma N_of_Nat_succ (n : Lean.Nat) : Lean.N_of_Nat (Lean.Nat_succ n) = N.succ (Lean.N_of_Nat n).' not in ex:
        raise Fail('rocq/Expr.v has no N_of_Nat_succ at Lean.N_of_Nat (Lean.Nat_succ n) = N.succ (Lean.N_of_Nat n)')


def proof_of(flat, i, what, name):
    """The sentences and end of the proof of the lemma whose statement starts at flat[i]."""
    m = re.match(r'.*? Proof\. (.*?)(Qed|Defined|Admitted)\.', flat[i:])
    if not m:
        raise Fail('%s: no proof of %s' % (name, what))
    if m.group(2) != 'Qed':
        raise Fail('%s: %s ends with %s, not Qed' % (name, what, m.group(2)))
    return sentences(m.group(1))


def check_common(name, text, tag, values):
    """What every generated Entry file has; returns its code flattened and where its chain is."""
    src = code(text)
    flat = ' '.join(src.split())
    bad = re.findall(r'\b(Admitted|admit|Axiom|Parameter|Conjecture)\b', src)
    if bad:
        raise Fail('%s: %s in the generated file' % (name, bad[0]))
    big = sorted(set(n for n in re.findall(r'(?<![\w.])[0-9]+', src) if int(n) >= 5000) - set(values or []))
    if big:
        raise Fail('%s: the number %s in the generated code, not one of the values %s' % (name, big[0], values or []))
    head = 'Lemma %s_chain : ' % tag
    i_chain = flat.find(head)
    if i_chain < 0 or flat.count(head) != 1:
        raise Fail('%s: not one lemma %s_chain' % (name, tag))
    i_req = flat.find('From LeanImport Require Lean.')
    i_double = flat.find(DOUBLE)
    i_ltac = flat.find('Ltac bin_lits :=')
    if i_req < 0 or i_double < 0 or i_ltac < 0:
        raise Fail('%s: missing %s' % (name, 'From LeanImport Require Lean.' if i_req < 0 else
                                         'the lemma N_of_Nat_double as stated' if i_double < 0 else 'Ltac bin_lits'))
    if not i_req < i_double < i_ltac < i_chain:
        raise Fail('%s: the Require, N_of_Nat_double and bin_lits are not in that order before %s_chain' % (name, tag))
    double_proof = flat[i_double + len(DOUBLE):i_ltac]
    if not re.match(r'^ Proof\. .* Qed\. $', double_proof):
        raise Fail('%s: N_of_Nat_double is not proved by Proof ... Qed' % name)
    ltac = flat[i_ltac:flat.find('.', flat.find(' end', i_ltac) + 4) + 1]
    for need in ('context [Lean.N_of_Nat ?n]', 'rewrite N_of_Nat_double', 'rewrite Bridge.Expr.N_of_Nat_succ'):
        if need not in ltac:
            raise Fail('%s: bin_lits has no %s' % (name, need))
    return flat, i_chain


def chain_proof(flat, i_chain, tag, name, chain_def, adm):
    m = re.match(r'Lemma %s_chain : (.*?)\. Proof\. (.*?)(Qed|Defined|Admitted)\.' % re.escape(tag), flat[i_chain:])
    if not m:
        raise Fail('%s: no proof of %s_chain' % (name, tag))
    stmt, proof, end = m.group(1), sentences(m.group(2)), m.group(3)
    want_stmt = ('%s adm entry Compare%s.E_all = true' if adm else '%s entry Compare%s.E_all = true') % (chain_def, ROW['x'])
    if stmt != want_stmt:
        raise Fail('%s: %s_chain states %r, not %r' % (name, tag, stmt, want_stmt))
    if end != 'Qed':
        raise Fail('%s: %s_chain ends with %s, not Qed' % (name, tag, end))
    if proof[:1] != ['unfold ' + chain_def]:
        raise Fail('%s: the chain proof starts with %r, not unfold %s' % (name, proof[:1], chain_def))
    return proof


def diagnostics(flat, name, at):
    evs = re.findall(r'Eval [a-z_]+ in \("(ENTRY_[A-Z_]+)", match (.*?) with', flat)
    names = [e for e, _ in evs]
    if names != ['ENTRY_DIFF', 'ENTRY_MAIN_ONLY'] or '"ENTRY_CHAIN"' in flat:
        # <t>_chain proves the chain; a full lazy of it ran over 600 s at a binary numeral
        raise Fail('%s: the diagnostics are %s, not ENTRY_DIFF and ENTRY_MAIN_ONLY with no ENTRY_CHAIN' % (name, names))
    for _, ev in evs:
        if ev != at:
            raise Fail('%s: a diagnostic at %s, not at %s' % (name, ev, at))


def check_plain(name, flat, i_chain, tag, adm):
    """The plain chain proof (no C5_ADM, or C5_ADM=1 at an input with no binary numeral)."""
    chain_def = 'FrontendEntry.entry_chain_adm_b' if adm else 'FrontendEntry.entry_chain_b'
    proof = chain_proof(flat, i_chain, tag, name, chain_def, adm)
    if len(proof) != 6:
        raise Fail('%s: the proof of %s_chain has %d sentences, not 6: %s' % (name, tag, len(proof), proof))
    lz = re.match(r'^with_strategy transparent \[([^\]]*)\] lazy -\[([^\]]*)\]$', proof[1])
    if not lz:
        raise Fail('%s: the second sentence %r is not c5\'s strategy lazy -[...]' % (name, proof[1]))
    if 'Integers.Int64.repr' not in lz.group(1).split():
        raise Fail('%s: the strategy list of the chain\'s lazy has no Integers.Int64.repr' % name)
    missing = [b for b in BLOCKED if b not in lz.group(2).split()]
    if missing:
        raise Fail('%s: the chain\'s lazy unfolds %s (not in its -[...] list)' % (name, ' '.join(missing)))
    if proof[2:] != ['rewrite ?Bridge.Memory.uint64_ofNat_match', 'bin_lits', 'vm_compute', 'reflexivity']:
        raise Fail('%s: the chain proof after lazy is %s, not rewrite ?Bridge.Memory.uint64_ofNat_match, bin_lits, vm_compute, reflexivity' % (name, proof[2:]))
    diagnostics(flat, name, 'FrontendEntry.entry_program entry')
    for part in ('Section Numeral.', 'Definition ks ', 'Lemma u64_at ', 'Lemma %s_program ' % tag, 'c5_u64_nums'):
        if part in flat:
            raise Fail('%s: %s in the plain form (no numeral)' % (name, part))


U64 = 'Bridge.ImportStep.UInt64'
LIT = 'Bridge.ImportStep.OfNat_ofNat_inst1 Bridge.ImportStep.UInt64 ?n (Bridge.ImportStep.UInt64_instOfNat ?n)'
PROGRAM_AT = ('Bridge.Program.program_of_lean (Bridge.ImportStep.LeanCodegen_EmitC_EntryPointClight_zeroParameterProgram '
              '(input_at %s) (Bridge.ImportStep.BridgeGeneralEntry_Entry_entry entry) (ShortPath.entry_function entry))')


def numeral_parts(tag, values):
    """The sentences (flattened code) that the C5_ADM=1 form has at the numerals `values`, in
    their order: (what, the sentence's start, its proof's sentences or None for a Definition)."""
    m = len(values)
    cs, zs, ks = ' '.join('c%d' % i for i in range(m)), ' '.join('z%d' % i for i in range(m)), ' '.join('k%d' % i for i in range(m))
    parts = [('ks', 'Definition ks : list %s := ltac:(let b := c5_input in let l := c5_u64_nums b in exact l)' % U64, None)]
    for i in range(m):
        pat = 'cons _ (' * i + 'cons ?t _' + ')' * i
        parts.append(('k%d' % i, 'Definition k%d : %s := ltac:(let l := eval cbv delta [ks] in ks in lazymatch l with %s => exact t | _ => fail "ks has no numeral %d" end)' % (i, U64, pat, i), None))
    parts.append(('ks_eq', 'Lemma ks_eq : ks = [%s]' % '; '.join('k%d' % i for i in range(m)), ['reflexivity']))
    abs_ = ''.join(' let t := eval cbv delta [k%d] in k%d in let b := c5_abs b t c%d in' % (i, i, i) for i in range(m))
    parts.append(('input_at', 'Definition input_at (%s : %s) : Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_ProgramInput := '
                  'ltac:(let b := c5_input in%s match b with | context [Bridge.ImportStep.UInt64_instOfNat ?n] => match n with '
                  'context [Lean.double] => fail 3 "a binary UInt64 numeral of the entry\'s input is left" end | _ => exact b end)' % (cs, U64, abs_), None))
    parts.append(('input_eq', 'Lemma input_eq : Bridge.ImportStep.BridgeGeneralEntry_Entry_input entry = input_at %s' % ks, ['reflexivity']))
    parts.append(('Section', 'Section Numeral', None))
    parts.append(('Variables', 'Variables %s : %s' % (cs, U64), None))
    parts.append(('cq_c', 'Definition cq_c : Clight.program := ltac:(let x := eval lazy in (%s) in lazymatch x with | OK ?cq => exact cq | _ => '
                  'fail "the translation of the entry program at input_at is not OK" end)' % (PROGRAM_AT % cs), None))
    parts.append(('cq_ok', 'Lemma cq_ok : %s = OK cq_c' % (PROGRAM_AT % cs), ['lazy', 'reflexivity']))
    for i in range(m):
        parts.append(('zc%d' % i, 'Definition zc%d : Z := ltac:(let x := eval cbv delta [cq_c] in cq_c in match x with | context [Integers.Int64.repr ?w] => '
                      'match w with context [c%d] => exact w end | _ => fail 1 "no Int64.repr of c%d in cq_c" end)' % (i, i, i), None))
    zabs = ''.join(' let w := eval cbv delta [zc%d] in zc%d in let r := constr:(Integers.Int64.repr w) in let x := c5_abs x r z%d in' % (i, i, i) for i in range(m))
    left = ''.join(' | context [c%d] => fail "c%d is left in cq_c after its Int64.repr zc%d"' % (i, i, i) for i in range(m))
    parts.append(('cq_z', 'Definition cq_z (%s : Integers.Int64.int) : Clight.program := ltac:(let x := eval cbv delta [cq_c] in cq_c in%s '
                  'lazymatch x with%s | _ => exact x end)' % (zs, zabs, left), None))
    parts.append(('cq_c_z', 'Lemma cq_c_z : cq_c = cq_z%s' % ''.join(' (Integers.Int64.repr zc%d)' % i for i in range(m)), ['reflexivity']))
    parts.append(('End', 'End Numeral', None))
    for i in range(m):
        parts.append(('zc_u%d' % i, 'Lemma zc_u%d c%d : Integers.Int64.repr (zc%d c%d) = Bridge.Expr.uint64_of_lean c%d' % (i, i, i, i, i), ['lazy', 'reflexivity']))
    parts.append(('uint64_ofNat_k', 'Lemma uint64_ofNat_k (n : Lean.Nat) : Bridge.Expr.uint64_of_lean (Bridge.ImportStep.OfNat_ofNat_inst1 '
                  'Bridge.ImportStep.UInt64 n (Bridge.ImportStep.UInt64_instOfNat n)) = Integers.Int64.repr (Z.of_N (Lean.N_of_Nat n))',
                  ['exact (Bridge.Memory.uint64_ofNat_match n)']))
    parts.append(('u64_at', 'Lemma u64_at (d : %s) (z : Integers.Int64.int) : Bridge.Expr.uint64_of_lean d = z -> forall c, c = d -> '
                  'Bridge.Expr.uint64_of_lean c = z' % U64, ['intros H c E', 'subst c', 'exact H']))
    for i, v in enumerate(values):
        parts.append(('%s_k%d' % (tag, i), 'Lemma %s_k%d : Bridge.Expr.uint64_of_lean k%d = Integers.Int64.repr %s%%Z' % (tag, i, i, v),
                      ['unfold k%d' % i, 'rewrite uint64_ofNat_k', 'bin_lits',
                       'lazymatch goal with |- context [Lean.N_of_Nat _] => fail "a Lean numeral is left" | _ => idtac end', 'reflexivity']))
    vals = ''.join(' (Integers.Int64.repr %s%%Z)' % v for v in values)
    parts.append(('%s_program' % tag, 'Lemma %s_program : FrontendEntry.entry_program entry = OK (cq_z%s)' % (tag, vals),
                  ['unfold FrontendEntry.entry_program', 'rewrite input_eq, cq_ok, cq_c_z']
                  + ['rewrite zc_u%d, (u64_at _ _ %s_k%d) by reflexivity' % (i, tag, i) for i in range(m)] + ['reflexivity']))
    return parts, '(OK (cq_z%s) : Errors.res Clight.program)' % vals


def check_num(name, flat, i_chain, tag, values):
    """The C5_ADM=1 form at the binary numerals `values` (at least one), before the chain."""
    sents = sentences(flat[:i_chain])
    parts, ep = numeral_parts(tag, values)
    at = 0
    for what, start, proof in parts:
        hits = [j for j, s in enumerate(sents) if s == start]
        if len(hits) != 1:
            raise Fail('%s: %d sentences %r (%s), not one' % (name, len(hits), start[:160], what))
        if hits[0] < at:
            raise Fail('%s: %s is not after the sentences before it in the numeral form' % (name, what))
        at = hits[0] + 1
        if proof is not None:
            got = sents[at:at + len(proof) + 2]
            if got != ['Proof'] + proof + ['Qed']:
                raise Fail('%s: %s is proved by %s, not %s' % (name, what, got, ['Proof'] + proof + ['Qed']))
            at += len(proof) + 2
    ks = [s for s in sents if re.match(r'Lemma %s_k[0-9]* :' % re.escape(tag), s)]
    if len(ks) != len(values):
        raise Fail('%s: %d equations %s_k<i>, not %d' % (name, len(ks), tag, len(values)))
    if re.search(r'rewrite[^.]*\b%s_k[0-9]+\b(?!\))' % re.escape(tag), flat):
        raise Fail('%s: a rewrite at the closed uint64_of_lean k<i> (%s_k<i> not through u64_at)' % (name, tag))
    # <t>_word's own lazy keeps Lean.double folded (the entry's UInt32 word, not the input's UInt64
    # numerals; tests/check_signed.py checks that proof)
    no_word = re.sub(r'Lemma %s_word : .*? Qed\.' % re.escape(tag), '', flat)
    if re.search(r'lazy -\[[^\]]*(Lean\.double|uint64_of_lean)', no_word):
        raise Fail('%s: a lazy -[...] short of Lean.double or uint64_of_lean in the C5_ADM=1 form' % name)
    proof = chain_proof(flat, i_chain, tag, name, 'FrontendEntry.entry_chain_adm_b', True)
    if proof != ['unfold FrontendEntry.entry_chain_adm_b', 'rewrite %s_program' % tag, 'vm_compute', 'reflexivity']:
        raise Fail('%s: the C5_ADM=1 chain proof is %s, not unfold, rewrite %s_program, vm_compute, reflexivity' % (name, proof, tag))
    v_head = 'Lemma %s_main_void : ' % tag
    i_v = flat.find(v_head)
    if i_v < 0 or proof_of(flat, i_v, tag + '_main_void', name) != ['rewrite %s_program' % tag, 'vm_compute', 'reflexivity']:
        raise Fail('%s: %s_main_void is not proved by rewrite %s_program, vm_compute, reflexivity' % (name, tag, tag))
    diagnostics(flat, name, ep)


PROBE = [  # the probe's sentences (flattened code), in this order
    'Ltac c5_input := let b := eval cbv delta [Compare%(x)s.input] in Compare%(x)s.input in eval red in b',
    'Ltac c5_next_u64 b := match b with | context [%(lit)s] => match n with context [Lean.double] => constr:(Some '
    '(Bridge.ImportStep.OfNat_ofNat_inst1 Bridge.ImportStep.UInt64 n (Bridge.ImportStep.UInt64_instOfNat n))) end | _ => '
    'constr:(@None Bridge.ImportStep.UInt64) end',
    'Ltac c5_abs b t c := let y := eval pattern t in b in lazymatch y with ?F _ => eval cbv beta in (F c) end',
    'Ltac c5_u64_nums b := let r := c5_next_u64 b in lazymatch r with | Some ?t => let y := eval pattern t in b in lazymatch y with '
    '?F _ => let l := c5_u64_nums F in constr:(@cons Bridge.ImportStep.UInt64 t l) end | None => constr:(@nil Bridge.ImportStep.UInt64) end',
    'Ltac c5_bin n := lazymatch n with | Lean.Nat_zero => constr:(0%%N) | Lean.double ?m => let v := c5_bin m in constr:((2 * v)%%N) '
    '| Lean.Nat_succ ?m => let v := c5_bin m in constr:(N.succ v) end',
    'Ltac c5_bins l := lazymatch l with | nil => constr:(@nil N) | cons (Bridge.ImportStep.OfNat_ofNat_inst1 _ ?n _) ?r => '
    'let v := c5_bin n in let w := c5_bins r in constr:(cons v w) end',
    'Definition values : list N := ltac:(let b := c5_input in let l := c5_u64_nums b in let v := c5_bins l in exact v)',
    'Eval vm_compute in ("NUMERALS", values)',
]


def check_probe(name, text):
    flat = ' '.join(code(text).split())
    sents = sentences(flat)
    if re.findall(r'\b(Admitted|admit|Axiom|Parameter|Conjecture)\b', flat):
        raise Fail('%s: Admitted, admit, Axiom, Parameter or Conjecture in the probe' % name)
    big = [n for n in re.findall(r'(?<![\w.])[0-9]+', code(text)) if int(n) >= 5000]
    if big:
        raise Fail('%s: the number %s in the probe (a constant of one row)' % (name, big[0]))
    at = 0
    for want in PROBE:
        want = want % {'x': ROW['x'], 'lit': LIT}
        hits = [j for j, s in enumerate(sents) if s == want]
        if len(hits) != 1 or hits[0] < at:
            raise Fail('%s: not one sentence %r after the ones before it in the probe' % (name, want[:160]))
        at = hits[0] + 1


def check(c5):
    """Every case of CASES and REFUSED at c5.sh's text `c5`; the names of the cases checked."""
    out = []
    for name, adm, values, form in CASES:
        probe = num_out(values, form) if adm else None
        rc, output, ent, num, tag = render(c5, adm, probe)
        if rc != 0 or ent is None:
            raise Fail('%s: c5.sh ends with exit %d%s: %s' % (name, rc, '' if ent else ' and no Entry file',
                                                            ' | '.join(output.strip().split('\n')[-3:])))
        flat, i_chain = check_common(name, ent, tag, values)
        if not adm:
            if num is not None:
                raise Fail('%s: a probe Num file without C5_ADM' % name)
            check_plain(name, flat, i_chain, tag, False)
        else:
            if num is None:
                raise Fail('%s: no probe Num file at C5_ADM=1' % name)
            check_probe(name, num)
            if not values:
                if 'no binary UInt64 numeral in the entry' not in output:
                    raise Fail('%s: c5.sh does not say that the input has no binary numeral' % name)
                check_plain(name, flat, i_chain, tag, True)
            else:
                said = '%d binary UInt64 numerals in the entry\'s input' % len(values)
                if said not in output or (' '.join(values)) not in output:
                    raise Fail('%s: c5.sh does not say %r with the values %s' % (name, said, values))
                check_num(name, flat, i_chain, tag, values)
        out.append(name)
    for name, probe, said in REFUSED:
        rc, output, ent, num, tag = render(c5, True, probe)
        if rc == 0 or ent is not None:
            raise Fail('%s: c5.sh ends with exit %d%s, not exit 1 without one' % (name, rc, ' and an Entry file' if ent else ''))
        if 'FAIL' not in output or said not in output:
            raise Fail('%s: c5.sh does not FAIL with %r: %s' % (name, said, ' | '.join(output.strip().split('\n')[-3:])))
        out.append(name)
    return out


C4 = os.path.join(ROOT, 'audit', 'bridge', 'frontend', 'c4.py')
MAIN_CQ, MAIN_E, SAME, DIFF, UNDEF = 3, 5, 7, 9, 11   # identifiers (c4.decode's odd numbers)
# (name, the ENTRY_CHAIN line or None, the Entry .vo present (an empty file), an identifier E_all lacks, exit,
#  texts, texts that must not be said)
ASSUMED = ('chain_b assumed (compiled earlier: the <t>_chain lemma of EntryCertify1_sample00Wrap_F.v, '
           "whose .vo's provenance c4.py does not check)")
C4_ENTRY = [
    ('no ENTRY_CHAIN, an empty Entry .vo', None, True, False, 0,
     ['Skip.check_norm in TransportCheck.chain_b proves the pair if the chain holds (assumed, compiled earlier)',
      "cq's and E_all's tables), assumed (compiled earlier)", ASSUMED + '; main by main_call_b; left: 0: none'],
     ['chain_b true']),
    ('no ENTRY_CHAIN, an empty Entry .vo, an identifier E_all lacks', None, True, True, 1,
     [ASSUMED + '; main by main_call_b; left: 1: '], ['chain_b true']),
    ('no ENTRY_CHAIN, no Entry .vo', None, False, False, 2, ['the entry chain is not proved'], ['assumed']),
    ('an older .out, ENTRY_CHAIN Some false', 'false', True, False, 1,
     ['chain_b false', 'the entry chain (chain_b false)'], ['assumed']),
    ('an older .out, ENTRY_CHAIN Some true', 'true', True, False, 0, ['chain_b true', 'left: 0: none'], ['assumed']),
]


def entry_out(chain, undef):
    rows = [(MAIN_CQ, 'Some false'), (SAME, 'Some true'), (DIFF, 'Some false')] + ([(UNDEF, 'None')] if undef else [])
    out = ('     = ("ENTRY_DIFF",\n       Some\n         (%d%%positive, %d%%positive,\n          [%s]))\n'
           '     : string * option (positive * positive * list (positive * option bool))\n'
           % (MAIN_CQ, MAIN_E, '; '.join('(%d%%positive, %s)' % r for r in rows)))
    if chain is not None:
        out += '     = ("ENTRY_CHAIN", Some %s)\n     : string * option bool\n' % chain
    return out + ('     = ("ENTRY_MAIN_ONLY", Some (true, true, true, true))\n'
                  '     : string * option (bool * bool * bool * bool)\n')


def check_c4entry():
    """c4.py entry at C4_ENTRY's synthetic .out files; the names of the cases checked."""
    out = []
    for name, chain, vo, undef, want, texts, unsaid in C4_ENTRY:
        with tempfile.TemporaryDirectory() as d:
            path = os.path.join(d, 'EntryCertify1_sample00Wrap_F.out')
            with open(path, 'w') as h:
                h.write(entry_out(chain, undef))
            if vo:
                open(path[:-len('.out')] + '.vo', 'w').close()
            r = subprocess.run([sys.executable, C4, 'entry', path], capture_output=True, text=True)
        said = r.stdout + r.stderr
        if r.returncode != want:
            raise Fail('c4.py entry, %s: exit %d, not %d: %s' % (name, r.returncode, want, ' | '.join(said.strip().split('\n')[-2:])))
        for t in texts:
            if t not in said:
                raise Fail('c4.py entry, %s: no %r in its output: %s' % (name, t, ' | '.join(said.strip().split('\n')[-2:])))
        for t in unsaid:
            if t in said:
                raise Fail('c4.py entry, %s: %r in its output: %s' % (name, t, ' | '.join(said.strip().split('\n')[-2:])))
        out.append('c4.py entry, ' + name)
    return out


def mutate(c5, old, new):
    if c5.count(old) != 1:
        raise Fail('negative case: the text %r is not once in c5.sh' % old)
    return c5.replace(old, new)


PLAIN_TAC = ('  chain_tac="$lazy_eq -[Bridge.Expr.uint64_of_lean Bridge.ImportStep.UInt64_ofNat Lean.double].\n'
             '  rewrite ?Bridge.Memory.uint64_ofNat_match.\n  bin_lits.\n  vm_compute. reflexivity."\n')
ADM_TAC = '    chain_tac="rewrite ${tag}_program.\n  vm_compute. reflexivity."\n'
NEGATIVE = [
    ('the plain lazy proof without bin_lits', PLAIN_TAC, '  chain_tac="$lazy_eq.\n  reflexivity."\n'),
    ('Lean.double unfolded', 'Bridge.ImportStep.UInt64_ofNat Lean.double].', 'Bridge.ImportStep.UInt64_ofNat].'),
    ('no bin_lits step', '  bin_lits.\n  vm_compute. reflexivity."\n', '  vm_compute. reflexivity."\n'),
    ('no Ltac bin_lits', 'Ltac bin_lits :=', 'Ltac bin_lits_unused :='),
    ('Admitted chain', '  $chain_tac\nQed.\n', '  $chain_tac\nAdmitted.\n'),
    ('C5_ADM=1 chain by the plain lazy at m >= 1', ADM_TAC, PLAIN_TAC),
    ('C5_ADM=1 diagnostics at entry_program entry',
     '    ep="(OK (cq_z$num_vals) : Errors.res Clight.program)"\n', '    ep="FrontendEntry.entry_program entry"\n'),
    ('C5_ADM=1 program without the numerals\' equations',
     '  rewrite zc_u$i, (u64_at _ _ ${tag}_k$i) by reflexivity."', '  rewrite zc_u$i."'),
    ('C5_ADM=1 closed rewrite with <t>_k<i>', '(u64_at _ _ ${tag}_k$i)', '${tag}_k$i'),
    ('C5_ADM=1 one value hardcoded in <t>_k<i>', 'Integers.Int64.repr $v%Z.\nProof.\n  unfold k$i.',
     'Integers.Int64.repr ' + MAX + '%Z.\nProof.\n  unfold k$i.'),
    ('C5_ADM=1 duplicate guard removed', '  if [ -n "$num_dup" ]; then\n', '  if false; then\n'),
    ('C5_ADM=1 input with no numeral refused',
     'the plain chain proof at the table adm"\n    num_block=""\n', 'the plain chain proof at the table adm"\n    exit 1\n'),
    ('C5_ADM=1 plain proof not taken at no numeral',
     'if [ -z "$adm_form" ] || [ "$num_m" = 0 ]; then\n', 'if [ -z "$adm_form" ]; then\n'),
    ('C5_ADM=1 no leftover check in input_at',
     'fail 3 \\"a binary UInt64 numeral of the entry\'s input is left\\"', 'idtac'),
    ('C5_ADM=1 no leftover check in cq_z',
     '    num_left="$num_left\n    | context [c$i] => fail \\"c$i is left in cq_c after its Int64.repr zc$i\\""\n', ''),
    ('C5_ADM=1 probe searching again without abstracting', 'let l := c5_u64_nums F in', 'let l := c5_u64_nums b in'),
    ('an ENTRY_CHAIN Eval put back', 'Eval lazy in ("ENTRY_MAIN_ONLY", match $ep with\n',
     'Eval lazy in ("ENTRY_CHAIN", match $ep with\n'
     '  | OK cq => Some (TransportCheck.chain_b FrontendCompare.globdef_b cq Compare$x.E_all)\n'
     '  | Error _ => None end).\n'
     'Eval lazy in ("ENTRY_MAIN_ONLY", match $ep with\n'),
]


def main():
    with open(C5) as h:
        c5 = h.read()
    try:
        check_bridge()
        done = check(c5)
        entry = check_c4entry()
    except Fail as e:
        print('check_c5chain: FAIL: ' + str(e))
        return 1
    if len(done) != len(CASES) + len(REFUSED):
        print('check_c5chain: FAIL: %d cases checked, not %d' % (len(done), len(CASES) + len(REFUSED)))
        return 1
    if len(entry) != len(C4_ENTRY):
        print('check_c5chain: FAIL: %d c4.py entry cases checked, not %d' % (len(entry), len(C4_ENTRY)))
        return 1
    for d in done + entry:
        print('check_c5chain: ok: ' + d)
    for what, old, new in NEGATIVE:
        try:
            bad = mutate(c5, old, new)
        except Fail as e:
            print('check_c5chain: FAIL: ' + str(e))
            return 1
        try:
            check(bad)
        except Fail as e:
            print('check_c5chain: negative (%s): fails as it must: %s' % (what, str(e)[:300]))
            continue
        print('check_c5chain: FAIL: negative (%s): passes' % what)
        return 1
    print('check_c5chain: %d generated cases, %d refused cases, %d c4.py entry cases and %d negative cases checked'
          % (len(CASES), len(REFUSED), len(C4_ENTRY), len(NEGATIVE)))
    return 0


if __name__ == '__main__':
    sys.exit(main())
