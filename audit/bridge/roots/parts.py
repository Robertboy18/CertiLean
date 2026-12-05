#!/usr/bin/env python3
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
"""parts.py IMPORT.v N [LINE...]: split IMPORT.v (written by ../uint/split.py) into N files Part1.v
.. PartN.v next to it, so that a long import runs as N stages, one Rocq run each: PartK.v Requires
the compiled Part(K-1) (From Roots Require Import Part<K-1>; the plugin keeps its table of declared
entries in a library object, so it carries over) and goes on from the next export line.  The cuts
are at the export LINEs given (each part starts at its LINE), or, for N = 2 without LINEs, just after
the line of the last replaced constant (the last Load), so that Part2.v loads no file.  Each part
repeats the Error Mode and the Line Timeout in force at its start (a Set is local to its file).
The Print Assumptions at the end of IMPORT.v go into the last part.  Prints "PartK.v FROM UNTIL LOADS"
for each part; exits 1 if a cut is not inside the export range of IMPORT.v."""
import os, re, sys
src, n = sys.argv[1], int(sys.argv[2])
cuts = [int(a) for a in sys.argv[3:]]
lines = open(src).read().splitlines()
imp = re.compile(r'Lean Import "([^"]*)" (\d+)(?: (\d+))?\.$')
if not cuts:
    if n != 2:
        sys.exit("parts.py: give N - 1 export lines for N = %d" % n)
    last_load = max(i for i, l in enumerate(lines) if l.startswith("Load "))
    m = next(imp.match(l) for l in lines[last_load + 1:] if imp.match(l))
    cuts = [int(m.group(2)) + 1]
if len(cuts) != n - 1 or cuts != sorted(set(cuts)):
    sys.exit("parts.py: need %d increasing cut lines, got %s" % (n - 1, cuts))
here = os.path.dirname(os.path.abspath(src))
mode, timeout = None, None
parts, cur, loads, start = [], [], 0, 1
def close(until):
    parts.append((cur, start, until, loads))
def header(k):
    h = ["From LeanImport Require Import Lean."]
    if k > 1:
        h.append("From Roots Require Import Part%d." % (k - 1))
    if mode:
        h.append('Set Lean Error Mode "%s".' % mode)
    if timeout:
        h.append("Set Lean Line Timeout %s." % timeout)
    return h
pending = list(cuts)
for l in lines:
    if l == "From LeanImport Require Import Lean.":
        continue
    m = re.match(r'Set Lean Error Mode "(\w+)"\.$', l)
    if m:
        mode = m.group(1)
        cur.append(l)
        continue
    m = re.match(r"Set Lean Line Timeout (\d+)\.$", l)
    if m:
        timeout = m.group(1)
        cur.append(l)
        continue
    m = imp.match(l)
    if m:
        rel, a, b = m.group(1), int(m.group(2)), m.group(3) and int(m.group(3))
        while pending and a < pending[0] and (b is None or pending[0] < b):
            c = pending.pop(0)
            cur.append('Lean Import "%s" %d %d.' % (rel, a, c))
            close(c)
            cur, loads, start, a = header(len(parts) + 1), 0, c, c
        if pending and a == pending[0]:
            c = pending.pop(0)
            close(c)
            cur, loads, start = header(len(parts) + 1), 0, c
        cur.append('Lean Import "%s" %d%s.' % (rel, a, "" if b is None else " %d" % b))
        continue
    if l.startswith("Load "):
        loads += 1
    cur.append(l)
close(None)
if pending or len(parts) != n:
    sys.exit("parts.py: cuts %s are not inside the export range of %s" % (pending or cuts, src))
for k, (body, a, b, ld) in enumerate(parts, 1):
    if k == 1:
        body = ["From LeanImport Require Import Lean."] + body
    with open(os.path.join(here, "Part%d.v" % k), "w") as f:
        f.write("\n".join(body) + "\n")
    print("Part%d.v %d %s %d" % (k, a, "end" if b is None else b, ld))
