#!/usr/bin/env python3
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
"""Print the declarations of an NDJSON export (lean4export 3.1.0) with
their line numbers: `ndjson_names.py FILE [FROM [TO]]`."""
import json, sys
path = sys.argv[1]
lo = int(sys.argv[2]) if len(sys.argv) > 2 else 1
hi = int(sys.argv[3]) if len(sys.argv) > 3 else 10**12
names = {0: ""}
def nm(i):
    return names.get(i, "?%d" % i)
with open(path) as f:
    for ln, l in enumerate(f, 1):
        if l.startswith('{"in"'):
            d = json.loads(l)
            if "str" in d:
                p = nm(d["str"]["pre"]); s = d["str"]["str"]
            else:
                p = nm(d["num"]["pre"]); s = str(d["num"]["i"])
            names[d["in"]] = (p + "." + s) if p else s
            continue
        if ln < lo or ln > hi:
            if ln > hi: break
            continue
        if l.startswith('{"il"') or l.startswith('{"ie"') or l.startswith('{"app') or l.startswith('{"const') or l.startswith('{"bvar') or l.startswith('{"forallE') or l.startswith('{"lam') or l.startswith('{"sort') or l.startswith('{"letE') or l.startswith('{"proj') or l.startswith('{"natVal') or l.startswith('{"strVal') or l.startswith('{"meta') or l.startswith('{"mdata'):
            continue
        d = json.loads(l)
        k = list(d)[0]
        v = d[k]
        if k == "inductive":
            print(ln, k, " ".join(nm(t["name"]) for t in v["types"]))
        elif isinstance(v, dict) and "name" in v:
            print(ln, k, nm(v["name"]), len(l))
