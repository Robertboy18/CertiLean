#!/usr/bin/env python3
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
"""Per-declaration outcome of an import: `import_table.py EXPORT LOG [PREFIX]`.

Lists every declaration of EXPORT (NDJSON from lean4export) whose name starts
with PREFIX (default LeanCodegen.CompCert.V318.) as imported or skipped, with
the root cause of a skip (as scripts/skip_roots.py computes it), and prints
counts per namespace (Concrete.X for a capitalized X, else the first
component).  Auxiliary declarations (match_, _proof_, _sunfold, eq_, ...) are
counted with their namespace."""
import json, re, sys, collections

export, log = sys.argv[1], sys.argv[2]
prefix = sys.argv[3] if len(sys.argv) > 3 else 'LeanCodegen.CompCert.V318.'

names = {0: ''}
decls = []
with open(export) as f:
    for l in f:
        if l.startswith('{"in"'):
            d = json.loads(l)
            if 'str' in d:
                p, s = names.get(d['str']['pre'], '?'), d['str']['str']
            else:
                p, s = names.get(d['num']['pre'], '?'), str(d['num']['i'])
            names[d['in']] = (p + '.' + s) if p else s
            continue
        m = re.match(r'\{"(def|thm|opaque|axiom|inductive|quot)"', l)
        if not m:
            continue
        v = json.loads(l)[m.group(1)]
        if m.group(1) == 'inductive':
            for t in v['types']:
                decls.append(('inductive', names[t['name']]))
        elif isinstance(v, dict) and 'name' in v:
            decls.append((m.group(1), names[v['name']]))

lines = open(log, errors='replace').read().split('\n')
cause = {}
for i, l in enumerate(lines):
    m = re.match(r'Skipping: Error at line \d+ \(for ([^)]*)\)', l)
    if m:
        nxt = lines[i + 1] if i + 1 < len(lines) else ''
        mm = re.match(r'missing (\S+)', nxt)
        cause[m.group(1)] = ('missing', mm.group(1)) if mm else ('root', nxt.strip()[:80])

def root(n, seen=()):
    k, v = cause[n]
    if k == 'root' or n in seen:
        return n
    return root(v, seen + (n,)) if v in cause else v

per_ns = collections.defaultdict(lambda: [0, 0])
skipped = []
for kind, n in decls:
    if not n.startswith(prefix):
        continue
    parts = n[len(prefix):].split('.')
    ns = ('.'.join(parts[:2]) if parts[0] == 'Concrete' and len(parts) > 2 and parts[1][:1].isupper()
          else parts[0])
    if n in cause:
        per_ns[ns][1] += 1
        skipped.append((n, kind, root(n)))
    else:
        per_ns[ns][0] += 1
tot = [sum(v[0] for v in per_ns.values()), sum(v[1] for v in per_ns.values())]
print(f'| namespace under {prefix.rstrip(".")} | imported | skipped |')
print('|---|---:|---:|')
for ns, (a, b) in sorted(per_ns.items()):
    print(f'| {ns} | {a} | {b} |')
print(f'| total | {tot[0]} | {tot[1]} |')
print()
for n, kind, r in skipped:
    print(f'skipped {kind} {n} <- {r}')
