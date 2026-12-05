#!/usr/bin/env python3
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
"""Group the skipped declarations of an import log by root cause.

Usage: skip_roots.py LOG.  A skipped declaration whose error is
"missing X" is charged to the root cause of X; other errors are roots."""
import re, sys, collections
lines = open(sys.argv[1], errors='replace').read().split('\n')
cause = {}
for i, l in enumerate(lines):
    m = re.match(r'Skipping: Error at line \d+ \(for ([^)]*)\)', l)
    if not m:
        continue
    nxt = lines[i + 1] if i + 1 < len(lines) else ''
    mm = re.match(r'missing (\S+)', nxt)
    cause[m.group(1)] = ('missing', mm.group(1)) if mm else ('root', nxt.strip()[:100])
def root(n, seen=()):
    k, v = cause.get(n, ('root', '?'))
    if k == 'root' or n in seen:
        return n
    return root(v, seen + (n,)) if v in cause else v
groups = collections.defaultdict(list)
for n in cause:
    groups[root(n)].append(n)
for r, ns in sorted(groups.items(), key=lambda kv: -len(kv[1])):
    why = cause[r][1] if r in cause else 'not in export'
    v318 = sum(1 for n in ns if n.startswith('LeanCodegen.CompCert.V318'))
    print(f"{len(ns):4d} skipped ({v318:3d} V318) <- {r}: {why}")
