#!/usr/bin/env python3
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
"""split.py EXPORT OUT.v MODE TIMEOUT_AT NAME=FILE...: write OUT.v, the import of EXPORT (an NDJSON
export of lean4export 3.1.0) in Error Mode MODE ("Fail" or "Skip"), split just before the line of
each Lean constant NAME, where FILE (its checked replacement, patch 0009) is loaded.  TIMEOUT_AT is
"-" for a Line Timeout of 30 s from the first entry on, or one of the FILEs: no timeout (the plugin's
default) until that FILE is loaded, then 30 s, as in ../rocq/ImportStep.v.  MODE "Fail" also prints
the assumptions of each replacement (NAME with "_" for "." and the suffix "_checked", or CHECKED for
NAME=FILE:CHECKED).  Every NAME must be declared in EXPORT; the script prints "NAME LINE" for each,
in the order of the export.  Two other forms of argument: "@first=FILE" loads FILE once, just
before the first (in the order of the export) of the replacements named after it on the command line,
after the earlier "@first" files (../roots/RootNat.v and RootInt.v, whose lemmas need constants of
the export); "@alone=FILE+DEP..." is the same for the replacements named after it, but loads only the
"@first" files DEP... before FILE, and the replacements of later "@first" groups do not load FILE
(../roots/RootBits.v, which needs RootNat.v and constants that only some exports have); a NAME=-
(or NAME=-:CHECKED) loads no file of its own, only the "@first" files of its group, just before
NAME's line (the replacement is in one of them); "@slow=NAME:SECONDS" sets
the Line Timeout to SECONDS for the entry of NAME alone and back to 30 s after it (only where the
30 s bound holds).

Universe instances: the plugin declares instance i > 0 of a
universe-polymorphic constant C (C_inst<i>; for an inductive also its constructors and its recursors
C_inst<i>_recl and C_inst<i>_indl) only at its first use (lean.ml ensure_exists), which can come after
the load point of a FILE that names it (the certify rows: Eq_ndrec_inst1,
List_eq_getElem_of_length_eq_three_inst1, List__sizeOf_inst_inst1).  The script reads from EXPORT
the instances each loaded FILE names; an instance that no entry before the load point uses (at that
entry's instance 0) is declared at C's own line instead: that one entry is imported with
"Set Lean Upfront Instantiation" (every instance of C at once, lean.ml declare_instances).  The
script stops with an error when C is declared after the load point, or when FILE names the recursor
of a group with one recursor as C_rec or C_rec_inst<j> (the plugin's names are C_recl and C_indl,
with the instance of C); the recursors of a nested or mutual group keep the name C_rec_inst<j>
(lean.ml name_for: instance j of the recursor, declared with instance j >> 1 of the group, or j when
Lean's recursor has no motive universe; for example the copies of a casesOn at a motive in Prop of
../roots/lerefl.py).  A
checked replacement of an instance i > 0 ("Register X as lean.C_inst<i>.checked", loaded before C's
line like that of instance 0) needs nothing here: the import checks it where it declares C_inst<i>,
at C's line or at its first use (lean.ml declare_def, get_checked_def)."""
import os, re, subprocess, sys
export, out, mode, timeout_at = sys.argv[1:5]
slow = dict(a.split("=", 1)[1].rsplit(":", 1) for a in sys.argv[5:] if a.startswith("@slow="))
files, checked, first, group = {}, {}, [], {}
alone, alone_need = set(), None
for a in sys.argv[5:]:
    if a.startswith("@first="):
        first.append(a.split("=", 1)[1])
        alone_need = None
        continue
    if a.startswith("@alone="):
        f, *deps = a.split("=", 1)[1].split("+")
        missing_deps = [d for d in deps if d not in first]
        if missing_deps:
            sys.exit("@alone=%s: %s is not an earlier @first file" % (f, " ".join(missing_deps)))
        first.append(f)
        alone.add(len(first) - 1)
        alone_need = [first.index(d) for d in deps] + [len(first) - 1]
        continue
    if a.startswith("@"):
        continue
    n, f = a.split("=", 1)
    group[n] = alone_need if alone_need is not None else [g for g in range(len(first)) if g not in alone]
    if ":" in f:
        f, checked[n] = f.split(":", 1)
    files[n] = f
names = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "scripts", "ndjson_names.py")
listing = subprocess.run([sys.executable, names, export], check=True, capture_output=True, text=True).stdout
decl = [(int(w[0]), w[2]) for w in (l.split() for l in listing.splitlines()) if len(w) > 2]
at = sorted((ln, n) for ln, n in decl if n in files)
slow_at = sorted((ln, n) for ln, n in decl if n in slow)
missing = sorted((set(files) | set(slow)) - {n for _, n in at + slow_at})
if missing:
    sys.exit("%s: not declared: %s" % (export, " ".join(missing)))
rel = os.path.relpath(export, os.path.dirname(os.path.abspath(out)))
# A replacement file names Lean's Eq in full: the plugin declares the projection of a Lean structure
# field under the bare field name, so in a closure with Nat.Internal.Linear.ExprCnstr (field eq) the
# short name eq is that projection, a constant (the import fails with "Invalid notation for pattern").
def code(path):
    s, out_, depth, i = open(path).read(), [], 0, 0
    while i < len(s):
        if s.startswith("(*", i): depth, i = depth + 1, i + 2
        elif depth and s.startswith("*)", i): depth, i = depth - 1, i + 2
        else:
            if not depth: out_.append(s[i])
            i += 1
    return "".join(out_)
here = os.path.dirname(os.path.abspath(out))
for f in sorted((set(files.values()) | set(first)) - {"-"}):
    m = re.search(r"(?<![\w.'])(eq|eq_refl)(?![\w'])", code(os.path.join(here, f)))
    if m:
        sys.exit("%s: write LeanImport.Lean.%s, not the short name %s (in this closure it may be the "
                 "projection of a structure field %s)" % (f, m.group(1), m.group(1), m.group(1)))
# the load point of each FILE: the line of the first replacement that loads it (as in the loop below)
load_at, seen_first = {}, set()
for ln, n in at:
    for g in group[n]:
        if g not in seen_first:
            seen_first.add(g)
            load_at.setdefault(first[g], ln)
    if files[n] != "-":
        load_at.setdefault(files[n], ln)
inst_re = re.compile(r"(?<![\w.'])([A-Za-z_][\w']*?)_inst(\d+)(?:_(recl|indl))?(?![\w'])")
rec_re = re.compile(r"(?<![\w.'])([A-Za-z_][\w']*?_rec)(?:_inst\d+)?(?![\w'])")
wanted = {}   # FILE -> {(Rocq base name, instance)}
for f, ln in load_at.items():
    if f == "-":
        continue
    c = code(os.path.join(here, f))
    wanted[f] = {(m.group(1), int(m.group(2))) for m in inst_re.finditer(c) if int(m.group(2))}
    wanted[f] |= {(m.group(1), -1) for m in rec_re.finditer(c)}
upfront = []   # (line of C, C, FILE, instance)
if any(wanted.values()):
    import bisect, json
    def rocq_base(comps):   # lean.ml name_for_core (leanName.ml to_coq_string), as ../roots/l2r.py rocq_name
        merged = []
        for c in comps:
            if isinstance(c, int):
                if merged: merged[-1] += str(c)
                else: merged.append(str(c))
            else:
                merged.append(c)
        def clean(t):
            t = "".join(ch if ord(ch) < 128 else "_UU%04x_" % ord(ch) for ch in t)
            for a, b in (("@", "__at__"), ("?", "__q"), ("!", "__B"), ("#", "__hash")):
                t = t.replace(a, b)
            return t
        return "_".join(clean(c) for c in merged)
    nm, lv, refs, decl_lines = {0: []}, {0: ("zero",)}, [], []
    decl_kinds = tuple('{"%s"' % kd for kd in ("def", "thm", "inductive", "axiom", "opaque", "quot"))
    owner = {}   # Lean name index -> (line of its entry, index of its owner, role, number of levels)
    nrecs = {}   # index of the first type of a group -> its number of recursors
    with open(export, encoding="utf-8") as fh:
        for k, l in enumerate(fh, 1):
            if l.startswith('{"in"'):
                o = json.loads(l)
                nm[o["in"]] = nm[o["str"]["pre"]] + [o["str"]["str"]] if "str" in o else nm[o["num"]["pre"]] + [o["num"]["i"]]
            elif l.startswith('{"il"'):
                o = json.loads(l)
                lv[o["il"]] = next((key,) + (tuple(v) if isinstance(v, list) else (v,)) for key, v in o.items() if key != "il")
            elif l.startswith('{"const"'):
                o = json.loads(l)
                refs.append((k, o["const"]["name"], o["const"]["us"]))
            elif l.startswith(decl_kinds):
                o = json.loads(l)
                decl_lines.append(k)
                if "inductive" in o:
                    ind = o["inductive"]
                    t0 = ind["types"][0]
                    nt = len(t0.get("levelParams", []))
                    for t in ind["types"]:
                        owner[t["name"]] = (k, t["name"], "type", nt)
                    for t in ind["ctors"]:
                        owner[t["name"]] = (k, t.get("induct", t0["name"]), "ctor", nt)
                    for t in ind["recs"]:
                        owner[t["name"]] = (k, t0["name"], "rec", len(t.get("levelParams", [])) - nt)
                    nrecs[t0["name"]] = len(ind["recs"])
                else:
                    for key, v in o.items():
                        if isinstance(v, dict) and "name" in v:
                            owner[v["name"]] = (k, v["name"], "const", 0)
    def zero(x):
        t = lv[x]
        if t[0] == "zero": return True
        if t[0] == "max": return zero(t[1]) and zero(t[2])
        if t[0] == "imax": return zero(t[2])
        return False   # succ, or a level parameter (nonzero at the user's instance 0)
    by_base = {}
    for idx, (ln, own, role, nmot) in owner.items():
        by_base.setdefault(rocq_base(nm[idx]), (ln, own, role, nmot))
    for f, want in sorted(wanted.items()):
        for base, i in sorted(want):
            # the recursors of a nested or mutual group (more than one) keep their own names, with the
            # suffix _inst<j> of the recursor's instance j (lean.ml declare_nested_recs and the mutual
            # schemes, name_for), declared with instance j >> 1 of the group (j when Lean has no motive
            # universe); for example roots/lerefl.py's copy of Clight.CType.casesOn at a motive in
            # Prop names LeanCodegen_CompCert_V318_Clight_CType_rec_inst1
            if base in by_base and by_base[base][2] == "rec" and nrecs.get(by_base[base][1], 1) > 1:
                if i > 0 and (i >> by_base[base][3]) > 0:
                    ln, own = by_base[base][0], by_base[base][1]
                    if ln > load_at[f]:
                        sys.exit("%s: names %s_inst%d, but %s declares its group at line %d, after the file's "
                                 "load point (line %d)" % (f, base, i, export, ln, load_at[f]))
                    upfront.append((ln, own, f, i >> by_base[base][3]))
                continue
            if i < 0:
                if base in by_base and by_base[base][2] == "rec":
                    sys.exit("%s: %s is not a name of the import: the recursor of %s is %s_recl (motive in "
                             "Type) or %s_indl (motive in SProp), with _inst<i> after %s for instance i of it"
                             % (f, base, base[:-4], base[:-4], base[:-4], base[:-4]))
                continue
            if base not in by_base or by_base[base][2] == "rec":
                continue   # not a constant of this export (Lean.v's, or the file's own)
            ln, own, _, _ = by_base[base]
            if ln > load_at[f]:
                sys.exit("%s: names %s_inst%d, but %s declares %s at line %d, after the file's load point "
                         "(line %d)" % (f, base, i, export, ".".join(map(str, nm[own])), ln, load_at[f]))
            upfront.append((ln, own, f, i))
    # an instance is declared before line P when an entry before P uses it at the entry's instance 0
    # (lean4export writes the expressions of an entry just before its line)
    want_own = {own for _, own, _, _ in upfront}
    used = {}
    for k, name, us in refs:
        o = owner.get(name)
        if o is None or o[1] not in want_own:
            continue
        j = sum(1 << b for b, x in enumerate(us) if zero(x))
        if o[2] == "rec" and o[3] == 1:
            j >>= 1   # the motive's universe comes first
        user = decl_lines[bisect.bisect_left(decl_lines, k)]
        key = (o[1], j)
        used[key] = min(used.get(key, user), user)
    upfront = sorted({(ln, own) for ln, own, f, i in upfront
                      if not ((own, i) in used and used[(own, i)] < load_at[f])})
lines = ["From LeanImport Require Import Lean.", 'Set Lean Error Mode "%s".' % mode]
if timeout_at == "-":
    lines.append("Set Lean Line Timeout 30.")
# split points: (line, 0, NAME) loads the replacement of NAME before its line; (line, 1, NAME) and
# (line + 1, -1, NAME) bracket the entry of a slow NAME
points = sorted([(ln, 0, n) for ln, n in at] + [(ln, 1, n) for ln, n in slow_at]
                + [(ln + 1, -1, n) for ln, n in slow_at]
                + [(ln, 2, ".".join(map(str, nm[own]))) for ln, own in upfront]
                + [(ln + 1, -2, ".".join(map(str, nm[own]))) for ln, own in upfront])
bound = timeout_at == "-"
prev = 1
for ln, kind, n in points:
    if ln > prev:
        lines.append('Lean Import "%s" %d %d.' % (rel, prev, ln))
        prev = ln
    if kind == 0:
        for g in group[n]:
            if first[g]:
                lines.append('Load "%s".' % first[g])
                first[g] = None
        if files[n] != "-":
            lines.append('Load "%s".' % files[n])
        if files[n] == timeout_at:
            lines.append("Set Lean Line Timeout 30.")
            bound = True
        print(n, ln)
    elif kind in (2, -2):
        lines.append("Set Lean Upfront Instantiation." if kind == 2 else "Unset Lean Upfront Instantiation.")
        if kind == 2:
            print(n, ln, "upfront", file=sys.stderr)
    else:
        if not bound:
            sys.exit("@slow=%s: the entry comes before the 30 s bound" % n)
        lines.append("Set Lean Line Timeout %s." % (slow[n] if kind == 1 else "30"))
        if kind == 1:
            print(n, ln, "slow", slow[n])
lines.append('Lean Import "%s" %d.' % (rel, prev))
if mode == "Fail":
    lines += ["Print Assumptions %s." % checked.get(n, n.replace(".", "_") + "_checked") for _, n in at]
with open(out, "w") as f:
    f.write("\n".join(lines) + "\n")
