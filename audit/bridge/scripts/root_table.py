#!/usr/bin/env python3
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
"""root_table.py EXPORT LOG... : the table of the roots of the skipped entries of one Error Mode
"Skip" import of EXPORT, split into the logs LOG... (in order; an entry skipped as "missing X" is
charged to the root of X, as skip_roots.py does, across the logs).  One tab-separated row per
root, most skipped entries first: export line, Lean name, kind, universe parameters (number and
names, from the export), entries skipped (the root and every entry charged to it), and the error
of the root.  NOTES (optional, a file of "NAME<TAB>text" lines) adds a last column."""
import json, re, sys, collections
export, logs = sys.argv[1], sys.argv[2:]
notes = {}
if logs and logs[0].startswith('--notes='):
    for l in open(logs.pop(0).split('=', 1)[1]):
        if l.strip() and not l.startswith('#'):
            n, t = l.rstrip('\n').split('\t', 1)
            notes[n] = t
cause, info = {}, {}
for log in logs:
    lines = open(log, errors='replace').read().split('\n')
    for i, l in enumerate(lines):
        m = re.match(r'Skipping: Error at line (\d+) \(for ([^)]*)\): (\{.*)', l)
        if not m:
            continue
        nxt = lines[i + 1] if i + 1 < len(lines) else ''
        mm = re.match(r'missing (\S+)', nxt)
        n = m.group(2)
        cause[n] = ('missing', mm.group(1)) if mm else ('root', nxt.strip()[:100])
        try:
            j = json.loads(m.group(3))
            kind, body = next(iter(j.items()))
            lp = body.get('levelParams', [])
            name_id = body.get('name')
        except Exception:
            kind, lp, name_id = '?', [], None
        info[n] = (int(m.group(1)), kind, lp, name_id)
def root(n, seen=()):
    k, v = cause.get(n, ('root', '?'))
    if k == 'root' or n in seen:
        return n
    return root(v, seen + (n,)) if v in cause else v
groups = collections.defaultdict(list)
for n in cause:
    groups[root(n)].append(n)
# Lean names (and level parameter names) of the export, by name index
want = set()
for r in groups:
    if r in info:
        want.add(info[r][3]); want.update(info[r][2])
names = {0: ''}
with open(export) as f:
    for l in f:
        if l.startswith('{"in"'):
            j = json.loads(l)
            s = j.get('str') or j.get('num')
            if 'str' in j:
                p = names.get(s['pre'], '?')
                names[j['in']] = (p + '.' if p else '') + s['str']
            else:
                p = names.get(s['pre'], '?')
                names[j['in']] = (p + '.' if p else '') + str(s['i'])
print('\t'.join(['line', 'root', 'kind', 'universe parameters', 'entries skipped', 'error',
                 'replacement'] if notes else ['line', 'root', 'kind', 'universe parameters',
                 'entries skipped', 'error']))
for r, ns in sorted(groups.items(), key=lambda kv: (-len(kv[1]), info.get(kv[0], (0,))[0])):
    if r not in info:
        print('\t'.join(['-', r, '-', '-', str(len(ns)), 'not in the logs (%s)' % cause.get(r, ('', 'not in export'))[1]]))
        continue
    line, kind, lp, nid = info[r]
    lean = names.get(nid, r)
    ups = '%d (%s)' % (len(lp), ' '.join(names.get(u, '?') for u in lp)) if lp else '0'
    row = [str(line), lean, kind, ups, str(len(ns)), cause[r][1]]
    if notes:
        row.append(notes.get(lean, ''))
    print('\t'.join(row))
