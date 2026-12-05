#!/usr/bin/env python3
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
"""Check that the runtime contracts enter a theorem only as premises.

usage: check_premises.py [--contracts V]... [--source V]... [--allow ALLOW]
                         [--classify CENTRAL [--statement LIST]] LOG...

The runtime functions of lean.h are CompCert external calls, so their
behaviour is a relation that CompCert leaves open (the Parameter
Events.external_functions_sem).  Their contracts (the records of the
contracts files, by default audit/compcert/LeanRuntimeContracts.v and
audit/compcert/LeanRuntimeHelpers.v) may enter a theorem only as premises
of its statement, never as an Axiom or Parameter.  Each LOG is the log of a
Rocq file with one Print Assumptions command and, optionally, one Check of
the same theorem before it (run.sh writes such files as PS_<name>.v).

For each LOG the script

1. reads the Print Assumptions block ("Axioms:", "Section Variables:", or
   "Closed under the global context"; the flag lines "X relies on ...",
   also when Rocq wraps a long name: a line that is the name X alone, then a
   line "relies on ...", indented or not, are the one flag, normalised as a
   one-line flag; a section variable "X : T", or in Rocq 9.2's form the name
   X alone, then a line ": T", with T continued on indented lines).
   An assumption is a RUNTIME-CONTRACT assumption, and the LOG fails, when
   - its name lies in the module of a contracts file, or its last component
     is a record or a field of a contracts file, starts with "lean_" or
     "contract_", or contains "contract" or "runtime" (any case); or
   - its type mentions a record or a field of a contracts file, a string
     "lean_..." (as a literal or in the String/Ascii form that Rocq prints
     without string_scope), Events.external_functions_sem, extcall_sem or
     extcall_properties.
   CompCert's own Events.external_functions_sem, external_functions_properties,
   inline_assembly_sem and inline_assembly_properties are the only
   exceptions: the first is the relation the contracts constrain.
2. reads the statement: the Check block of the LOG, or else the Theorem,
   Lemma, Corollary or Fixpoint (a proof by recursion, up to its first
   with) of that name in a --source file (its binders before
   the colon become a forall).  The Check block is the name, the line
   "     : <type>" and the indented lines of the type, then, when the type
   has evars (implicit arguments such as ?A that the Check does not fix),
   the "where" block that Rocq prints after it: one line "?X : [context |-
   type]" per evar, which may wrap onto lines indented by spaces, up to the
   first blank line or Print Assumptions header.  Any other line of a where
   block fails; the evars are not assumptions.  It finds each occurrence of a contract
   record and its polarity: a premise is an occurrence in negative position
   (left of an odd number of implications, or the type of a forall binder).
   A positive occurrence (a conclusion, as in a satisfiability theorem) is
   listed; an occurrence in a mixed position (under <->) or as an argument
   of another function fails, since the script cannot read its polarity.
   A statement that cannot be found fails.
3. with --allow ALLOW (the trusted assumptions, in the format of
   check_assumptions.py), fails on an axiom, section variable (named
   X@section-variable:T, as check_assumptions.py names it) or flag that ALLOW
   does not list.
4. with --classify CENTRAL (the central trusted list,
   audit/bridge/compose/trusted-assumptions.txt) and, optionally, --statement
   LIST (audit/bridge/frontend/compiler-statement.txt; in CENTRAL, LIST and
   ALLOW an entry is the first word of a line that is not blank and does not
   start with '#'), reads the summary that check_assumptions.py writes next to
   a LOG PA_<key>.log, assumptions-<key>.txt: its header gives K, the number
   of assumptions not in the list it was checked against, the next K lines
   name them (an "unparsed line: ..." entry is one), and its other lines are
   its "alias" lines.  The out-of-list names are those K names when that list
   is CENTRAL (its file name is CENTRAL's).  Otherwise (a theorem
   that applies CompCert's proofs is checked against log/trusted-compiled.txt,
   CENTRAL and LIST together, so its K is 0) they are recomputed against
   CENTRAL from the LOG: each axiom (and section variable, as X@section-variable:T)
   and each flag that CENTRAL does not list, except the flags of the alias
   lines, and the K names; a K name that the LOG does not list fails the LOG
   (a stale summary).  It prints one line "STATUS <LOG> <class>", the class being
   - report-only if an out-of-list name is in neither CENTRAL nor LIST (an
     "unparsed line: ..." entry always is);
   - else statement-only if K > 0 (every out-of-list name is in LIST);
   - else imported-premise if a premise of the statement (an occurrence in
     negative position, as in 2.) is Box, under any qualification, applied to
     an imported Lean constant: the head of Box's argument (inside its
     parentheses, if any) is a name that contains ".L." or starts with "L."
     or "ImportStep.";
   - else accepted.
   The script prints each out-of-list name of a report-only LOG that is in
   neither CENTRAL nor LIST ("report-only name: X"; for the compose logs of
   the c5 report variant, Eqdep.Eq_rect_eq.eq_rect_eq,
   Events.external_functions_properties and Events.inline_assembly_properties).
   The class by itself never fails a LOG.  A LOG fails if it has no summary
   ("no assumptions summary"), if its summary cannot be parsed or is the
   summary of another log, or if the summary names as out of the list a name
   that CENTRAL lists (a stale summary); such a LOG, and a LOG that cannot be
   read or has no statement, is report-only.  The script prints the imported
   premises it finds and ends with the count of each class.

A LOG that does not exist or cannot be read fails ("missing log").  Any line
of the LOG that the script does not know fails the LOG, so nothing passes
unread.  The script prints, for each LOG, the contract premises of the
statement, the counts, and every failure; it exits 1 if any LOG fails.
The theorem name is the name of the Check block, else the Print Assumptions
command of the .v file next to the LOG (LOG's directory or its parent), else
the LOG's file name without PA_/PS_ and .log.
"""
import argparse
import os
import re
import sys

ROOT = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..'))
COMPCERT_OWN = {'Events.external_functions_sem', 'Events.external_functions_properties',
                'Events.inline_assembly_sem', 'Events.inline_assembly_properties'}
HEADERS = ('Axioms:', 'Section Variables:')
CLOSED = 'Closed under the global context'
TOKEN = re.compile(r'"(?:[^"]|"")*"|<->|->|/\\|\\/|:=|[(){}\[\],:~|]|[A-Za-z_][\w.\']*|\S')
NAME = re.compile(r'^[A-Za-z_][\w.\']*$')
EVAR = re.compile(r'^\?[A-Za-z_][\w\']* : \[.*\|-.*\]$')
SUMMARY = re.compile(r'^(\S+): \d+ assumptions, (\d+) not in (\S+) \((\d+) import flags under a module alias, '
                     r'each Located as syntactically equal to a listed flag\)$')
CLASSES = ('accepted', 'imported-premise', 'statement-only', 'report-only')


def strip_comments(text):
    out, depth, i = [], 0, 0
    while i < len(text):
        if text.startswith('(*', i):
            depth += 1; i += 2; continue
        if depth and text.startswith('*)', i):
            depth -= 1; i += 2; continue
        if not depth:
            out.append(text[i])
        i += 1
    return ''.join(out)


def contract_names(paths):
    text = '\n'.join(strip_comments(open(p, encoding='utf-8').read()) for p in paths)
    records = set(re.findall(r'^\s*Record\s+(\w+)', text, re.M))
    fields = set(re.findall(r'^\s*(contract_\w+)\s*:', text, re.M))
    literals = set(re.findall(r'"(lean_\w+)"', text))
    return records, fields, literals


def decode_strings(text):
    """The strings that Rocq prints as String.String (Ascii.Ascii b0 .. b7) ... chains."""
    asc = re.compile(r'(?:Ascii\.)?Ascii((?:\s+(?:true|false)){8})')
    gap = re.compile(r'^\)\s*\(?\s*(?:String\.)?String\s*\(\s*$')
    out, cur, last = [], '', None
    for m in asc.finditer(text):
        bits = m.group(1).split()
        ch = chr(sum(1 << k for k, b in enumerate(bits) if b == 'true'))
        if last is not None and gap.match(text[last:m.start()]):
            cur += ch
        else:
            if cur:
                out.append(cur)
            cur = ch
        last = m.end()
    if cur:
        out.append(cur)
    return out + re.findall(r'"([^"]*)"', text)


def last(name):
    return name.rsplit('.', 1)[-1]


class Names:
    def __init__(self, records, fields, literals, modules):
        self.records, self.fields, self.literals = records, fields, literals
        self.modules = modules

    def bad_name(self, q):
        n = last(q)
        for m in self.modules:
            if q.startswith(m + '.') or ('.' + m + '.') in q:
                return 'a constant of %s.v' % m
        if n in self.records or n in self.fields:
            return 'a contract record or field'
        if n.startswith('lean_') or n.startswith('contract_'):
            return 'a lean_/contract_ name'
        if re.search(r'(?i)contract|runtime', n):
            return 'a contract/runtime name'
        return None

    def bad_type(self, q, ty):
        if q in COMPCERT_OWN:
            return None
        toks = {last(t) for t in TOKEN.findall(ty)}
        hit = sorted(toks & (self.records | self.fields))
        if hit:
            return 'its type mentions ' + ', '.join(hit)
        strs = [s for s in decode_strings(ty) if s.startswith('lean_')]
        if strs:
            return 'its type mentions the string "%s"' % strs[0]
        for t in ('external_functions_sem', 'extcall_sem', 'extcall_properties'):
            if t in toks:
                return 'its type mentions ' + t
        return None


def parse_log(lines):
    """-> (check, assumptions, flags, errors); check = (name, type) or None;
    assumptions = [(kind, name, type)]."""
    errors, check, blocks, flags, assumptions = [], None, 0, [], []
    i, n = 0, len(lines)
    while i < n:
        l = lines[i]
        if not l.strip() or l.startswith('TIME_'):
            i += 1; continue
        if re.match(r'^File "[^"]*", line \d+, characters \d+-\d+:$', l) and i + 1 < n and lines[i + 1].startswith('Warning:'):
            i += 2
            while i < n and lines[i - 1].rstrip()[-1:] != ']' and (lines[i].startswith(' ') or not lines[i - 1].rstrip().endswith(']')):
                if re.match(r'^(File |Axioms:|Closed under|Section Variables:)', lines[i]):
                    break
                i += 1
            continue
        if NAME.match(l) and i + 1 < n and lines[i + 1].startswith('     : '):
            if check is not None:
                errors.append('a second Check block (%s)' % l)
            body = [lines[i + 1][7:]]
            i += 2
            while i < n and lines[i].startswith(' '):
                body.append(lines[i].strip()); i += 1
            check = (l.strip(), ' '.join(body))
            if i < n and lines[i] == 'where':
                i = where_block(lines, i + 1, errors)
            continue
        if l == CLOSED or l in HEADERS:
            blocks += 1 if l != 'Section Variables:' else 0
            kind = {'Axioms:': 'axiom', 'Section Variables:': 'section variable'}.get(l)
            i += 1
            if kind is None:
                continue
            while i < n and lines[i].strip() and lines[i] not in HEADERS and lines[i] != CLOSED and not lines[i].startswith('TIME_'):
                e = lines[i]
                m = re.match(r'^(\S+) relies on (.+)\.$', e)
                if m:
                    flags.append(flag(m.group(1), m.group(2)))
                    i += 1; continue
                m = re.match(r'^\s*relies on (.+)\.$', lines[i + 1]) if NAME.match(e) and i + 1 < n else None
                if m:  # a long name that Rocq wrapped before "relies on"
                    flags.append(flag(e, m.group(1)))
                    i += 2; continue
                m = (re.match(r'^:(?: (.*))?$', lines[i + 1]) if kind == 'section variable' and i + 1 < n
                     and re.match(r"^[A-Za-z_][\w.']*$", e) else None)
                if m:  # Rocq 9.2's section variable: the name alone, then ": T" (as check_assumptions.py reads it)
                    ty = [m.group(1)] if m.group(1) else []
                    i += 2
                    while i < n and lines[i].startswith(' '):
                        ty.append(lines[i].strip()); i += 1
                    assumptions.append((kind, e, ' '.join(ty)))
                    continue
                m = re.match(r'^([A-Za-z_][\w.\']*) :(?: (.*))?$', e)
                if not m:
                    errors.append('unparsed line %d: %s' % (i + 1, e)); i += 1; continue
                ty = [m.group(2)] if m.group(2) else []
                i += 1
                while i < n and lines[i].startswith(' '):
                    ty.append(lines[i].strip()); i += 1
                assumptions.append((kind, m.group(1), ' '.join(ty)))
            continue
        errors.append('unparsed line %d: %s' % (i + 1, l))
        i += 1
    if blocks != 1:
        errors.append('%d Print Assumptions blocks (expected 1)' % blocks)
    return check, assumptions, flags, errors


def flag(name, kind):
    """The flag "name relies on kind." as name@kind: the kind without its article, '-' for spaces."""
    return '%s@%s' % (name, re.sub(r'^(an?|the) ', '', kind).replace(' ', '-'))


def where_block(lines, i, errors):
    """Read the where block of a Check from line i: lines "?X : [context |- type]", each
    possibly wrapped onto lines indented by spaces, up to a blank line or a Print
    Assumptions header; any other line is an error.  -> the line after the block."""
    n = len(lines)
    while i < n and lines[i].strip() and lines[i] not in HEADERS and lines[i] != CLOSED:
        j = i + 1
        while j < n and lines[j].startswith(' ') and lines[j].strip():
            j += 1
        if not EVAR.match(lines[i] + ''.join(' ' + l.strip() for l in lines[i + 1:j])):
            errors.append('unparsed line %d in a where block: %s' % (i + 1, lines[i]))
        i = j
    return i


def theorem_name(log, check):
    if check:
        return check[0]
    base = os.path.basename(log)[:-4] if log.endswith('.log') else os.path.basename(log)
    for d in (os.path.dirname(log), os.path.dirname(os.path.dirname(os.path.abspath(log)))):
        v = os.path.join(d, base + '.v')
        if os.path.exists(v):
            m = re.search(r'Print Assumptions\s+([\w.\']+)\s*\.', open(v, encoding='utf-8').read())
            if m:
                return m.group(1)
    return re.sub(r'^P[AS]_', '', base)


def source_statement(name, sources):
    n = last(name)
    for src in sources:
        raw = open(src, encoding='utf-8').read()
        text = strip_comments(raw)
        m = re.search(r'(?:^|\n)\s*(Theorem|Lemma|Corollary|Proposition|Fact|Remark|Fixpoint)\s+%s(?![\w\'])(.*?)(?:\bProof\b\s*\.|:=)' % re.escape(n), text, re.S)
        if not m:
            continue
        body = m.group(2).strip().rstrip('.')
        if m.group(1) == 'Fixpoint':  # a proof by Fixpoint: drop {struct x} and the mutual 'with' parts
            body = re.sub(r'\{\s*struct\s+\w+\s*\}', '', re.split(r'\bwith\b', body)[0]).strip()
        toks = TOKEN.findall(body)
        depth, cut = 0, None
        for k, t in enumerate(toks):
            if t in '({[':
                depth += 1
            elif t in ')}]':
                depth -= 1
            elif t == ':' and depth == 0:
                cut = k; break
        if cut is None:
            continue
        binders, ty = toks[:cut], toks[cut + 1:]
        line = raw[:raw.find(n, raw.find(m.group(0).strip()[:12]))].count('\n') + 1 if n in raw else 0
        where = '%s:%d' % (os.path.relpath(src, ROOT) if os.path.abspath(src).startswith(ROOT) else src, line)
        return (['forall'] + binders + [','] + ty if binders else ty), where
    return None, None


def split_top(toks, seps):
    """Split at depth-0 tokens in seps; -> list of (sep_before, part)."""
    parts, cur, depth, sep = [], [], 0, None
    for t in toks:
        if t in ('(', '{', '['):
            depth += 1
        elif t in (')', '}', ']'):
            depth -= 1
        if depth == 0 and t in seps:
            parts.append((sep, cur)); cur, sep = [], t
        else:
            cur.append(t)
    parts.append((sep, cur))
    return parts


def polarity(toks, pol, records, out):
    """Record (record_name, polarity, argument text) for each record occurrence;
    polarity +1 positive, -1 negative (a premise), 0 mixed/unknown."""
    depth = 0
    for k, t in enumerate(toks):
        if t in ('(', '{', '['):
            depth += 1
        elif t in (')', '}', ']'):
            depth -= 1
        elif depth == 0 and t in ('->', 'forall', 'exists', 'fun'):
            if t == '->':
                polarity(toks[:k], -pol, records, out)
                polarity(toks[k + 1:], pol, records, out)
                return
            segment(toks[:k], pol, records, out)
            j, d = k + 1, 0
            while j < len(toks) and not (d == 0 and toks[j] in (',', '=>')):
                d += toks[j] in ('(', '{', '[')
                d -= toks[j] in (')', '}', ']')
                j += 1
            bpol = {'forall': -pol, 'exists': pol, 'fun': 0}[t]
            binders(toks[k + 1:j], bpol, records, out)
            polarity(toks[j + 1:], pol if t != 'fun' else 0, records, out)
            return
    segment(toks, pol, records, out)


def binders(toks, pol, records, out):
    groups, depth, cur = [], 0, []
    for t in toks:
        if t in ('(', '{', '[') and depth == 0:
            if cur:
                groups.append(cur)
            cur = []; depth += 1; continue
        if t in (')', '}', ']') and depth == 1:
            groups.append(cur); cur = []; depth -= 1; continue
        depth += t in ('(', '{', '[')
        depth -= t in (')', '}', ']')
        cur.append(t)
    if cur:
        groups.append(cur)
    for g in groups:
        if ':' in g:
            polarity(g[g.index(':') + 1:], pol, records, out)


def segment(toks, pol, records, out):
    if not toks:
        return
    parts = split_top(toks, ('<->',))
    if len(parts) > 1:
        for _, p in parts:
            segment(p, 0, records, out)
        return
    for _, p in split_top(toks, ('/\\', '\\/')):
        q, sign = p, pol
        while q and q[0] == '~':
            q, sign = q[1:], -sign
        if not q:
            continue
        if q[0] == '(' and matching(q, 0) == len(q) - 1:
            polarity(q[1:-1], sign, records, out)
        elif last(q[0]) in records:
            out.append((q[0], sign, ' '.join(q[1:])))
            for t in q[1:]:
                if last(t) in records:
                    out.append((t, 0, ''))
        else:
            for t in q:
                if last(t) in records:
                    out.append((t, 0, ''))


def matching(toks, i):
    depth = 0
    for k in range(i, len(toks)):
        depth += toks[k] in ('(', '{', '[')
        depth -= toks[k] in (')', '}', ']')
        if depth == 0:
            return k
    return -1


def read_list(path):
    """The entries of a list file: the first word of each line that is not blank and not a '#' line."""
    return {l.split()[0] for l in open(path, encoding='utf-8') if l.strip() and not l.startswith('#')}


def read_summary(log):
    """The out-of-list entries of the summary assumptions-<key>.txt that check_assumptions.py
    writes next to the log PA_<key>.log: the K lines after its header, the flags of its alias
    lines and the list it names.  -> ((entries, aliases, list), error)."""
    base = os.path.basename(log)
    m = re.match(r'^PA_(.+)\.log$', base)
    path = os.path.join(os.path.dirname(log), 'assumptions-%s.txt' % m.group(1)) if m else None
    if path is None or not os.path.exists(path):
        return (None, (), None), 'no assumptions summary'
    bad = 'unparsable assumptions summary %s: ' % path
    try:
        lines = [l.rstrip('\n') for l in open(path, encoding='utf-8')]
    except (OSError, UnicodeDecodeError) as e:
        return (None, (), None), bad + str(e)
    h = SUMMARY.match(lines[0]) if lines else None
    if not h:
        return (None, (), None), bad + 'no check_assumptions.py header'
    if os.path.basename(h.group(1)) != base:
        return (None, (), None), bad + 'it is the summary of ' + h.group(1)
    k, n_alias = int(h.group(2)), int(h.group(4))
    body = lines[1:]
    if (len(body) != k + n_alias or not all(l.startswith('  ') and not l.startswith('  alias ') for l in body[:k])
            or not all(l.startswith('  alias ') for l in body[k:])):
        return (None, (), None), bad + 'not %d names and then %d alias lines after the header' % (k, n_alias)
    return ([l[2:] for l in body[:k]], [l[len('  alias '):].split(' = ')[0] for l in body[k:]], h.group(3)), None


def assumption_name(kind, q, ty):
    """An axiom or section variable as check_assumptions.py names it: an axiom by its name,
    a section variable as X@section-variable:T, T its type with each run of white space one space."""
    return q if kind == 'axiom' else '%s@section-variable:%s' % (q, ' '.join(ty.split()))


def log_names(assumptions, flags):
    """The assumptions of a LOG as check_assumptions.py names them: each axiom, each section
    variable as X@section-variable:T (assumption_name), each flag."""
    return {assumption_name(kind, q, ty) for kind, q, ty in assumptions} | set(flags)


def out_of_central(central, assumptions, flags, aliases, entries):
    """The names of a LOG not in CENTRAL (4.): those of log_names that CENTRAL does not list,
    without the alias flags, and the summary's entries."""
    own = {q for q in log_names(assumptions, flags) if q not in central and q not in aliases}
    return sorted(own | set(entries))


def imported(q):
    """An imported Lean constant: a name that contains ".L." or starts with "L." or "ImportStep."."""
    return '.L.' in q or q.startswith(('L.', 'ImportStep.'))


def imported_premises(toks):
    """The premises "Box X ..." of a statement (Box under any qualification, in negative
    position) whose X, the head of Box's argument, is an imported Lean constant."""
    occ, out = [], []
    polarity(toks, 1, {'Box'}, occ)
    for box, pol, args in occ:
        head = [t for t in args.split() if t not in ('(', '@')][:1]
        if pol == -1 and head and imported(head[0]):
            out.append('%s %s' % (box, args))
    return out


def classify(entries, central, statement, imports):
    """The class of a LOG from its out-of-list entries and its imported premises (see 4.)."""
    if any(q.startswith('unparsed line: ') or (q not in central and q not in statement) for q in entries):
        return 'report-only'
    if entries:
        return 'statement-only'
    return 'imported-premise' if imports else 'accepted'


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('--contracts', action='append', default=[])
    ap.add_argument('--source', action='append', default=[])
    ap.add_argument('--allow')
    ap.add_argument('--classify', metavar='CENTRAL')
    ap.add_argument('--statement', metavar='LIST')
    ap.add_argument('logs', nargs='+')
    a = ap.parse_args()
    if a.statement and not a.classify:
        ap.error('--statement needs --classify')
    contracts = a.contracts or [os.path.join(ROOT, 'audit', 'compcert', f + '.v')
                                for f in ('LeanRuntimeContracts', 'LeanRuntimeHelpers')]
    records, fields, literals = contract_names(contracts)
    where = ' and '.join(os.path.relpath(c) for c in contracts)
    if not records or not fields:
        print('check_premises: no contract record or field in %s' % where); return 1
    names = Names(records, fields, literals,
                  [os.path.splitext(os.path.basename(c))[0] for c in contracts])
    allowed = read_list(a.allow) if a.allow else None
    central = read_list(a.classify) if a.classify else None
    statement = read_list(a.statement) if a.statement else set()
    print('check_premises: %d records (%s), %d fields, %d lean_ strings in %s' % (
        len(records), ', '.join(sorted(records)), len(fields), len(literals), where))
    bad, classes = 0, dict.fromkeys(CLASSES, 0)
    for log in a.logs:
        try:
            lines = [l.rstrip('\n') for l in open(log, encoding='utf-8')]
        except (OSError, UnicodeDecodeError) as e:
            print('%s: cannot read the log' % log)
            print('  FAIL: missing log (%s)' % (getattr(e, 'strerror', None) or e))
            bad += 1
            if central is not None:
                classes['report-only'] += 1
                print('STATUS %s report-only' % log)
            continue
        check, assumptions, flags, errors = parse_log(lines)
        name = theorem_name(log, check)
        fails = list(errors)
        for kind, q, ty in assumptions:
            why = names.bad_name(q) or names.bad_type(q, ty)
            if why:
                fails.append('%s %s is a runtime-contract assumption: %s' % (kind, q, why))
            if allowed is not None and assumption_name(kind, q, ty) not in allowed:
                fails.append('%s %s is not a trusted assumption of %s' % (kind, assumption_name(kind, q, ty), a.allow))
        if allowed is not None:
            fails += ['flag %s is not a trusted assumption of %s' % (f, a.allow) for f in flags if f not in allowed]
        if check:
            toks, where = TOKEN.findall(check[1]), 'the Check in the log'
        else:
            toks, where = source_statement(name, a.source)
        occ = []
        if toks is None:
            fails.append('no statement of %s (no Check in the log, none in --source)' % name)
        else:
            polarity(toks, 1, records, occ)
        prem = [o for o in occ if o[1] == -1]
        other = [o for o in occ if o[1] != -1]
        for r, p, args in other:
            if p == 0:
                fails.append('%s %s is in a mixed position or an argument, not a premise' % (r, args))
        imports, cls, report_names, gone = [], None, [], []
        if central is not None:
            (entries, aliases, listed), err = read_summary(log)
            if entries is not None and os.path.basename(listed) != os.path.basename(a.classify):
                own = log_names(assumptions, flags)
                gone = [q for q in entries if q not in own and not q.startswith('unparsed line: ')]
                fails += ['the assumptions summary names %s as not in %s, which the log does not list (a stale summary)'
                          % (q, listed) for q in gone]
                entries = out_of_central(central, assumptions, flags, aliases, entries)
            report_names = [q for q in entries or () if q not in central and q not in statement]
            stale = sorted(q for q in entries or () if q in central)
            fails += [err] if err else []
            fails += ['the assumptions summary names %s as not in %s, which lists it (a stale summary)' % (q, a.classify)
                      for q in stale]
            imports = imported_premises(toks) if toks is not None else []
            cls = 'report-only' if err or stale or gone or toks is None else classify(entries, central, statement, imports)
        n_ax = sum(1 for k, _, _ in assumptions if k == 'axiom')
        print('%s: theorem %s, statement from %s' % (log, name, where))
        for r, p, args in prem:
            print('  premise: %s %s' % (r, args))
        for r, p, args in other:
            if p == 1:
                print('  conclusion: %s %s' % (r, args))
        for x in imports:
            print('  imported premise: ' + x)
        for q in report_names:
            print('  report-only name: ' + q)
        print('  %d contract premises, %d other contract occurrences, %d axioms, %d section variables, %d flags, %d failures' % (
            len(prem), len(other), n_ax, len(assumptions) - n_ax, len(flags), len(fails)))
        for f in fails:
            print('  FAIL: ' + f)
        if cls:
            classes[cls] += 1
            print('STATUS %s %s' % (log, cls))
        bad += bool(fails)
    if central is not None:
        print('check_premises classes: %d accepted, %d imported-premise, %d statement-only, %d report-only'
              % tuple(classes[c] for c in CLASSES))
    print('check_premises: %s, %d of %d logs fail' % ('FAILED' if bad else 'ok', bad, len(a.logs)))
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main())
