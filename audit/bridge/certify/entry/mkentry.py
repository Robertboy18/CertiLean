#!/usr/bin/env python3
# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Authors: Robert Joseph George
"""mkentry.py: the plain-data certificate of EntryCheck.check at one fragment row,
from the certificate file of certify --emit-certificate and certify's bridge line.

usage: mkentry.py <certificate .lean> <certify log> <output directory>
       mkentry.py --entry '<bridge entry line>' --ctype <i8|i16|i32>
                  <certificate .lean> <certify log> <output directory>
       mkentry.py --module <module> --function <f> --record <constant> --fragment <fragment>
                  --index <n> --ctype <i8|i16|i32> --entry '<bridge entry line>' <output directory>
                  (--calls <fuel> in place of --fragment: the calls form)
       mkentry.py --wrong-word <n> <entry certificate .lean> <output directory>
       mkentry.py --calls <fuel> <certificate .lean> <certify log> <output directory>

The certificate file is one that `lake exe certify --emit-certificate D --bridge f ...` staged or
published (D/.staging/<tag>.lean or D/<tag>.lean) and the log is that run's standard output; a row
whose module runs `certify_codegen f` itself can instead name its `f.codegen.record` (the second
form); a row whose bridge line the log lacks can be given its entry line by hand (the third form;
the kernel's check of the file decides whether it is right).

Writes <output directory>/LeanCodegenEntryCertificate/<tag>.lean (the module
LeanCodegenEntryCertificate.<tag>, <tag> the function with '.' as _2e_ and, where the certify table
has a function whose name differs only in case, the differing uppercase letters in hex: tag_of),
which imports LeanCodegen.EndToEnd.EntryCheck and the module alone and holds, under
LeanCodegenEntryCertificate.<f>:
  recording        the recording of the module (the closure of its shared subterms copied from the
                   certificate file, renamed into LeanCodegenEntryCertificate), or the module's
                   f.codegen.record;
  certificate      EntryCheck.Certificate: <recording, inlineClosure, filtered, index, route>,
                   plain data (the flags from the certificate's input: ofDefinedChecks -> filtered,
                   Config.lp64With true -> inlineClosure; the index from the bound check
                   `index < length` of f.codegen.input; the fragment from the route line, the
                   route `EntryCheck.Route.fragment` of it);
  certificate_input   certificate.input? is some (decide +kernel);
  pipelineInput    the pipeline input of the certificate (Option.get);
  entryIdentifier, entryArguments, entryResult, entryWord: the bridge's entry, from certify's line
                   `bridge f: entry c(args) word` and the C return type of `bridge f: every
                   argument ...` (int i8/i16/i32 unsigned -> uint8/uint16/uint32);
  checked          EntryCheck.check at them (the calls form: EntryCheck.Calls.check), Lean's Bool.  The
                   Rocq row ReleaseBox_<M>.v does not use it: its <tag>_checked is the imported check
                   at the row's entry and the imported certificate, decided by Rocq's kernel at Qed
                   (rowgen.py's BOX_REDUCTION, no vm_compute), and params/check-c4link.sh compiles it
                   only when $C4_BOX/BoxImport.vo exists (it does not yet);
  checked_eq       checked = true (decide +kernel);
  runs             EntryCheck.check_sound checked_eq: the run of the entry program to entryWord.
The fourth form is the negative check: from an entry certificate written by the others it writes
<output directory>/LeanCodegenEntryNegative/<tag>.lean, the same file with the result and the word
replaced by <n>, every name moved to LeanCodegenEntryNegative, and `checked_false : checked =
false` (decide +kernel) in place of checked_eq and runs: at a word the row does not return, the
kernel evaluates the same check to false.
The fifth form is the calls form, for a row outside the fragment whose C body
calls the lowered file's internal functions (Certify4_addOne: lean.h's lean_uint32_add): the same file
from the same inputs as the first form, but importing LeanCodegen.EndToEnd.EntryCheck.Calls in place of
LeanCodegen.EndToEnd.EntryCheck, with `certificate` the plain-data EntryCheck.Calls.Certificate
<recording, inlineClosure, filtered, index, fuel> (the fuel of the run of the C body and of the bodies it
calls; certify's callsFuel is 4096), `checked` EntryCheck.Calls.check and `runs` EntryCheck.Calls.check_sound
at checked_eq; the route line may be any route. The fourth form takes its files too.
MKENTRY_RUN, when set, names the certify run in the header. Prints one line: the path, the row,
the certificate fields and the size.
"""
import re, sys, os

ROOT = '_root_.'
CERT = '«LeanCodegenCertificate»'
NEW = '«LeanCodegenEntryCertificate»'

def guil(name):
    return '.'.join('«%s»' % p for p in name.split('.'))

# The certify table, whose rows' entry certificates are the files of ../entry (rowgen.py's ENTRIES).
TABLE = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'entries.txt')

def table_functions():
    """The functions of the certify table (the second field of each row)."""
    if not os.path.exists(TABLE):
        return []
    rows = [l.split() for l in open(TABLE, encoding='utf-8') if l.strip() and not l.startswith('#')]
    return [r[1] for r in rows if len(r) > 1]

def tag_of(name, names=()):
    """Bridge.tagOf: '.' -> _2e_ (the names of the rows have no other special characters), made
    case-safe over the table `names`: where another name of it gives a tag that differs only in
    case (System.Uri.UriEscape.letterA and lettera), an uppercase letter at a position where the
    two differ is written as its hex code (A as _41_), so that no two files of the table differ
    only in case and each checks out on a case-insensitive file system.  rowgen.py's cert_file."""
    tag = name.replace('.', '_2e_')
    twins = [t for t in (n.replace('.', '_2e_') for n in names) if t != tag and t.lower() == tag.lower()]
    return ''.join('_%02x_' % ord(ch) if ch.isupper() and any(t[i] != ch for t in twins) else ch
                   for i, ch in enumerate(tag))

SCALAR = {'uint8_t': 'uint8', 'uint16_t': 'uint16', 'uint32_t': 'uint32', 'uint64_t': 'uint64',
          'size_t': 'usize'}
CTYPE = {'i8': 'uint8', 'i16': 'uint16', 'i32': 'uint32'}

def parse_entry(line):
    m = re.search(r': entry [A-Za-z0-9_]+\((.*)\) (\d+)$', line.strip())
    if not m:
        raise SystemExit('mkentry: no entry in: ' + line[:200])
    args = []
    for a in filter(None, m.group(1).split(',')):
        am = re.fullmatch(r'\((\w+)\)(\d+)', a.strip())
        if not am or am.group(1) not in SCALAR:
            raise SystemExit('mkentry: argument not a scalar literal: ' + a)
        args.append('.%s %s' % (SCALAR[am.group(1)], am.group(2)))
    return args, int(m.group(2))

def bridge_lines(log, f):
    entry = ctype = None
    for line in open(log, encoding='utf-8', errors='replace'):
        if line.startswith('bridge %s: entry ' % f):
            entry = line.split(': Entry.Runs')[0]
        if line.startswith('bridge %s: every argument' % f):
            m = re.search(r'Clight\.CType\.int LeanCodegen\.CompCert\.V318\.Clight\.IntSize\.(i\d+) '
                          r'LeanCodegen\.CompCert\.V318\.Clight\.Signedness\.unsigned', line)
            ctype = m.group(1) if m else 'other'
    if entry is None or ctype is None:
        raise SystemExit('mkentry: no bridge lines of %s in %s' % (f, log))
    return entry, ctype

def declarations(text):
    """name -> declaration text, for the declarations of the certificate file."""
    decls = {}
    for block in text.split('\n\n/-- ')[1:]:
        block = '/-- ' + block
        m = re.search(r'\n(?:noncomputable def|def|theorem) (\S+) :', block)
        if m:
            decls[m.group(1)] = block.rstrip('\n')
    return decls

def closure(decls, start_text):
    refs = re.compile(r'@?(_root_\.%s(?:\.«[^»]*»)+\.«s\d+»)' % re.escape(CERT))
    seen, order, stack = set(), [], [start_text]
    def visit(t):
        for r in refs.findall(t):
            if r not in seen:
                seen.add(r)
                if r not in decls:
                    raise SystemExit('mkentry: no declaration of ' + r)
                visit(decls[r])
                order.append(r)
    visit(start_text)
    return order

def body_of(decl):
    return decl.split(' :=\n  ', 1)[1]

def write(outdir, module, f, recording_text, defs_text, inline, filtered, index, fragment,
          args, result_kind, word, source, fuel=None):
    if result_kind is None:
        raise SystemExit('mkentry: result type of %s is not an unsigned int of 8, 16 or 32 bits' % f)
    tag = tag_of(f, table_functions())
    if os.environ.get('MKENTRY_RUN'):
        source += ' (' + os.environ['MKENTRY_RUN'] + ')'
    ns = NEW + '.' + guil(f)
    result = '.%s %d' % (result_kind, word)
    b = lambda v: 'true' if v else 'false'
    if fuel is not None:
        text = calls_text(module, f, recording_text, defs_text, inline, filtered, index, fuel, args,
                          result, word, source, ns)
        fragment = 'calls form, fuel %d' % fuel
    else:
        text = fragment_text(module, f, recording_text, defs_text, inline, filtered, index, fragment,
                             args, result, word, source, ns)
        fragment = '.' + fragment
    d = os.path.join(outdir, 'LeanCodegenEntryCertificate')
    os.makedirs(d, exist_ok=True)
    path = os.path.join(d, tag + '.lean')
    with open(path, 'w', encoding='utf-8') as out:
        out.write(text)
    print('%s: %s of %s: certificate <recording, %s, %s, %d, %s>, arguments [%s], result %s, word %d, '
          '%d characters' % (path, f, module, b(inline), b(filtered), index, fragment,
                             ', '.join(args), result, word, len(text)))

def fragment_text(module, f, recording_text, defs_text, inline, filtered, index, fragment, args,
                  result, word, source, ns):
    b = lambda v: 'true' if v else 'false'
    return f'''/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

/-
Generated by audit/bridge/certify/entry/mkentry.py from {source}:
the plain-data certificate of `LeanCodegen.EndToEnd.EntryCheck.check` at the row `{f}` of
`{module}` (fragment {fragment}, arguments [{", ".join(args)}], result {result}, word {word}).
The certificate is data (`EntryCheck.Certificate`: the recording, `inlineClosure := {b(inline)}`,
`filtered := {b(filtered)}`, `index := {index}`, `route := .fragment .{fragment}`); the kernel evaluates
`check` to `true` (`checked_eq`, `decide +kernel`), and `runs` is `EntryCheck.check_sound` at it.
Rocq's `vm_compute` of `checked` is the per-program step of the consumer.
-/

import LeanCodegen.EndToEnd.EntryCheck
import {module}

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

{defs_text}namespace {ns}

open _root_.LeanCodegen.CompCert.V318
open _root_.LeanCodegen.CompCert.V318.Concrete
open _root_.LeanCodegen.EmitC
open _root_.LeanCodegen.EmitC.EntryPointClight
open _root_.LeanCodegen.EndToEnd
open _root_.LeanCodegen.EndToEnd.EntryCheck

/-- The recording of the module. -/
noncomputable def recording : _root_.LeanCodegen.EndToEnd.Recording :=
  {recording_text}

/-- The certificate of the check, plain data. -/
noncomputable def certificate : _root_.LeanCodegen.EndToEnd.EntryCheck.Certificate :=
  ⟨recording, {b(inline)}, {b(filtered)}, {index}, .fragment .{fragment}⟩

/-- The pipeline evaluates on the recording and its checks pass. -/
theorem certificate_input : certificate.input?.isSome = true := by
  decide +kernel

/-- The pipeline input of the certificate. -/
noncomputable def pipelineInput : _root_.LeanCodegen.EndToEnd.Closing.Input :=
  certificate.input?.get certificate_input

/-- The entry identifier of the bridge. -/
def entryIdentifier : _root_.LeanCodegen.CompCert.V318.Clight.Ident :=
  _root_.LeanCodegen.EmitC.LP64ClightContext.sourceIdentifier "lean_codegen_entry"

/-- The arguments of the entry. -/
def entryArguments : List _root_.LeanCodegen.Runtime.Scalar := [{", ".join(args)}]

/-- The result of the function at the arguments. -/
def entryResult : _root_.LeanCodegen.Runtime.Scalar := {result}

/-- The word that the entry returns. -/
def entryWord : UInt32 := {word}

/-- `EntryCheck.check` at the row: the Bool that the consumer evaluates. -/
noncomputable def checked : Bool :=
  _root_.LeanCodegen.EndToEnd.EntryCheck.check pipelineInput.program.input
    pipelineInput.identifier entryIdentifier pipelineInput.function entryArguments entryResult
    entryWord certificate

/-- The check holds at the row. -/
theorem checked_eq : checked = true := by
  decide +kernel

/-- The entry program of the row runs to `entryWord` (`EntryCheck.check_sound` at `checked_eq`). -/
theorem runs :
    ∀ program : CheckedProgram,
      program.input = zeroParameterProgram pipelineInput.program.input entryIdentifier
        (callEntry pipelineInput.identifier (LP64ClightContext.freshIdentifier 0)
          pipelineInput.function entryArguments) →
      ∀ (runtime : Concrete.Runtime.Interface)
        (state : ClightSemantics.State (clightModel program runtime)),
        ClightSemantics.InitialState (clightModel program runtime) program.input state →
        RunsToFinal program runtime state entryWord :=
  _root_.LeanCodegen.EndToEnd.EntryCheck.check_sound checked_eq

end {ns}
'''

def calls_text(module, f, recording_text, defs_text, inline, filtered, index, fuel, args, result,
               word, source, ns):
    b = lambda v: 'true' if v else 'false'
    calls = '_root_.LeanCodegen.EndToEnd.EntryCheck.Calls'
    return f'''/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

/-
Generated by audit/bridge/certify/entry/mkentry.py (the calls form) from {source}:
the plain-data certificate of `LeanCodegen.EndToEnd.EntryCheck.Calls.check` at the row `{f}` of
`{module}` (calls form, fuel {fuel}, arguments [{", ".join(args)}], result {result}, word {word}).
The certificate is data (`EntryCheck.Calls.Certificate`: the recording, `inlineClosure := {b(inline)}`,
`filtered := {b(filtered)}`, `index := {index}`, `fuel := {fuel}`); the kernel evaluates `check` to
`true` (`checked_eq`, `decide +kernel`): the run of the C body and of the bodies it calls gives the
result, and `runs` is `EntryCheck.Calls.check_sound` at it.
No Rocq consumer evaluates the calls form yet: its Rocq row (`ReleaseBox_<M>.v` in
`audit/bridge/certify/params/release`, generated from `params/rowgen/release/ReleaseBoxCalls.v.in`)
takes the calls form, and `params/check-c4link.sh` compiles it only when a Box
(`$C4_BOX/BoxImport.vo`) exists.
-/

import LeanCodegen.EndToEnd.EntryCheck.Calls
import {module}

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

{defs_text}namespace {ns}

open _root_.LeanCodegen.CompCert.V318
open _root_.LeanCodegen.CompCert.V318.Concrete
open _root_.LeanCodegen.EmitC
open _root_.LeanCodegen.EmitC.EntryPointClight
open _root_.LeanCodegen.EndToEnd
open _root_.LeanCodegen.EndToEnd.EntryCheck

/-- The recording of the module. -/
noncomputable def recording : _root_.LeanCodegen.EndToEnd.Recording :=
  {recording_text}

/-- The certificate of the check, plain data. -/
noncomputable def certificate : {calls}.Certificate :=
  ⟨recording, {b(inline)}, {b(filtered)}, {index}, {fuel}⟩

/-- The pipeline evaluates on the recording and its checks pass. -/
theorem certificate_input : certificate.input?.isSome = true := by
  decide +kernel

/-- The pipeline input of the certificate. -/
noncomputable def pipelineInput : _root_.LeanCodegen.EndToEnd.Closing.Input :=
  certificate.input?.get certificate_input

/-- The entry identifier of the bridge. -/
def entryIdentifier : _root_.LeanCodegen.CompCert.V318.Clight.Ident :=
  _root_.LeanCodegen.EmitC.LP64ClightContext.sourceIdentifier "lean_codegen_entry"

/-- The arguments of the entry. -/
def entryArguments : List _root_.LeanCodegen.Runtime.Scalar := [{", ".join(args)}]

/-- The result of the function at the arguments. -/
def entryResult : _root_.LeanCodegen.Runtime.Scalar := {result}

/-- The word that the entry returns. -/
def entryWord : UInt32 := {word}

/-- `EntryCheck.Calls.check` at the row: the Bool that the consumer evaluates. -/
noncomputable def checked : Bool :=
  {calls}.check pipelineInput.program.input
    pipelineInput.identifier entryIdentifier pipelineInput.function entryArguments entryResult
    entryWord certificate

/-- The check holds at the row. -/
theorem checked_eq : checked = true := by
  decide +kernel

/-- The entry program of the row runs to `entryWord` (`EntryCheck.Calls.check_sound` at
`checked_eq`). -/
theorem runs :
    ∀ program : CheckedProgram,
      program.input = zeroParameterProgram pipelineInput.program.input entryIdentifier
        (callEntry pipelineInput.identifier (LP64ClightContext.freshIdentifier 0)
          pipelineInput.function entryArguments) →
      ∀ (runtime : Concrete.Runtime.Interface)
        (state : ClightSemantics.State (clightModel program runtime)),
        ClightSemantics.InitialState (clightModel program runtime) program.input state →
        RunsToFinal program runtime state entryWord :=
  {calls}.check_sound checked_eq

end {ns}
'''

def from_file(cert, log, outdir, entry=None, ctype=None, fuel=None):
    text = open(cert, encoding='utf-8').read()
    m = re.search(r'for `([^`]+)` of `([^`]+)`', text)
    f, module = m.group(1), m.group(2)
    route = re.search(r'\nroute (\w+); (?:not )?in the fragment' if fuel is not None
                      else r'\nroute (\w+); in the fragment', text)
    if not route:
        raise SystemExit('mkentry: %s: not a fragment row' % cert)
    fragment = route.group(1)
    if fuel is None and fragment not in ('return', 'straightLine', 'casesLine'):
        raise SystemExit('mkentry: %s: route %s is not a fragment' % (cert, fragment))
    marks = dict(re.findall(r'\n(c\d+) \(([^)]*)\): ', text))
    decls = declarations(text)
    ns = ROOT + CERT + '.' + guil(f)
    ev = [c for c, owner in marks.items() if owner == f + '.codegen.evaluation_eq']
    inp = [c for c, owner in marks.items() if owner == f + '.codegen.input']
    if len(ev) != 1 or len(inp) != 1:
        raise SystemExit('mkentry: %s: evaluation_eq %s, input %s' % (cert, ev, inp))
    rdecl = decls[ns + '.«%s».«r»' % ev[0]]
    cfg = body_of(decls[ns + '.«%s».«cfg»' % ev[0]])
    rec = body_of(rdecl)
    order = closure(decls, rec)
    defs = ''.join(decls[n].replace(CERT, NEW) + '\n\n' for n in order)
    rec = rec.replace(CERT, NEW)
    pdecl = decls[ns + '.«%s».«p»' % inp[0]]
    im = re.search(r'«instLTNat» \(nat_lit (\d+)\)', pdecl)
    for n in ([] if im else closure(decls, body_of(pdecl))):
        im = im or re.search(r'^\s*\(@_root_\.«LT»\.«lt»\.\{0\} @_root_\.«Nat» @_root_\.«instLTNat» '
                             r'\(nat_lit (\d+)\)', body_of(decls[n]))
    if not im:
        raise SystemExit('mkentry: %s: no index bound in %s' % (cert, inp[0]))
    index = int(im.group(1))
    filtered = 'ofDefinedChecks»' in text
    inline = 'lp64With» @_root_.«Bool».«true»' in cfg or 'InlineClosure' in cfg
    source = os.path.basename(cert) + ' and ' + os.path.basename(log)
    if entry is None:
        entry, ctype = bridge_lines(log, f)
    else:
        source = os.path.basename(cert) + ' and the entry `' + entry + '` given by hand (the value \
of the constant; ' + os.path.basename(log) + ' has no bridge line of it)'
    args, word = parse_entry(entry)
    write(outdir, module, f, rec, defs, inline, filtered, index, fragment, args,
          CTYPE.get(ctype), word, source, fuel)

def wrong_word(word, entry, outdir):
    text = open(entry, encoding='utf-8').read()
    text, k1 = re.subn(r'(\ndef entryResult : [^\n]*:= \.\w+ )\d+\n', r'\g<1>%d\n' % word, text)
    text, k2 = re.subn(r'(\ndef entryWord : UInt32 := )\d+\n', r'\g<1>%d\n' % word, text)
    a = text.find('\n/-- The check holds at the row. -/')
    b = text.find('\nend ' + NEW)
    if (k1, k2) != (1, 1) or a < 0 or b < 0:
        raise SystemExit('mkentry: %s: not an entry certificate of mkentry.py' % entry)
    text = (text[:a] + '\n/-- The check fails at the word %d. -/\ntheorem checked_false : checked = false := by\n'
            '  decide +kernel\n' % word + text[b:]).replace(NEW, '«LeanCodegenEntryNegative»')
    d = os.path.join(outdir, 'LeanCodegenEntryNegative')
    os.makedirs(d, exist_ok=True)
    path = os.path.join(d, os.path.basename(entry))
    with open(path, 'w', encoding='utf-8') as out:
        out.write(text)
    print('%s: word %d, %d characters' % (path, word, len(text)))

def main(argv):
    if argv[:1] == ['--wrong-word']:
        wrong_word(int(argv[1]), argv[2], argv[3])
    elif argv[:1] == ['--module']:
        opts = dict(zip(argv[:-1:2], argv[1:-1:2]))
        outdir = argv[-1]
        args, word = parse_entry(opts['--entry'])
        fragment = opts.get('--fragment')
        write(outdir, opts['--module'], opts['--function'], '@' + ROOT + guil(opts['--record']), '',
              False, False, int(opts.get('--index', '0')), fragment, args, CTYPE.get(opts['--ctype']),
              word, '`' + opts['--function'] + '.codegen.record` of the module and the entry line ' + repr(opts['--entry'].split(': entry ')[-1]),
              int(opts['--calls']) if '--calls' in opts else None)
    elif argv[:1] == ['--calls']:
        from_file(argv[2], argv[3], argv[4], fuel=int(argv[1]))
    elif argv[:1] == ['--entry']:
        from_file(argv[4], argv[5], argv[6], argv[1], argv[3])
    else:
        from_file(argv[0], argv[1], argv[2])

if __name__ == '__main__':
    main(sys.argv[1:])
