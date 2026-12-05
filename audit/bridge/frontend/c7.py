#!/usr/bin/env python3
# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Authors: Robert Joseph George
"""C7 (audit/bridge/frontend/README.md, section C7): the emitted literal objects that
CompCert's C front end rejects, and the check of the description in LeanCodegenCertify/Literals.lean.

  c7.py CCOMP FLAGS OUT.md FILE.c...

For each FILE.c (Lean's emitted C, e.g. .lake/build/ir/<M>.c), it runs `CCOMP -S FLAGS` on a
copy, records each error with its line, and replaces the rejected line, a static
literal object `static const T name = {...};`, by its declaration `static const T name;`, then
runs CCOMP again, until CCOMP accepts the copy.  Each rejected line is sorted by its form: the
object type T and the initializer of its last member (a string literal, a brace list or the empty
braces `{}`).  The description of Literals.lean says that ccomp rejects exactly the literal lines
that are used or whose initializer has an empty brace list (`{` and `}` with only white space or a
comment between them, outside string and character literals): ccomp drops the static objects that
no function uses before it checks their initializers, and `{}` is a syntax error.  A literal line
is used when a line that is not a one-line static definition names it outside literals and
comments, or a used one-line static definition does (the closure in the original file).  Writes the table to OUT.md; exits 1 if an error is on a line
that is not a static literal object, if CCOMP still rejects a copy after as many runs as the file
has lines, or if the lines CCOMP rejects are not exactly the lines the description lists; prints
the count of these problems and of the files with a rejected line.  Writes the rejected lines of
each file to OUT.lines (OUT.md with the extension .lines), one line `FILE.c: n1 n2 ...` per file.
"""
import os
import re
import subprocess
import sys
import tempfile

LITERAL = re.compile(r"^static const (lean_[a-z]+_object) ([A-Za-z0-9_]+) = \{(.*)\}\s*;\s*$")
ERROR = re.compile(r"^(.*?):(\d+):(?:\d+:)? (.*)$")


def code(text):
    """`text` without its C string and character literals (each becomes `0`) and comments (each
    becomes a space; a line comment ends the text), as `Literals.code`."""
    out = []
    i = 0
    while i < len(text):
        c = text[i]
        if c in "\"'":
            out.append("0")
            i += 1
            while i < len(text) and text[i] != c:
                i += 2 if text[i] == "\\" else 1
            i += 1
        elif text.startswith("/*", i):
            out.append(" ")
            k = text.find("*/", i + 2)
            i = len(text) if k < 0 else k + 2
        elif text.startswith("//", i):
            break
        else:
            out.append(c)
            i += 1
    return "".join(out)


EMPTY = re.compile(r"\{\s*\}")


def empty(line):
    """Whether the initializer of the literal line `line` has an empty brace list."""
    m = LITERAL.match(line)
    return bool(m) and EMPTY.search(code(m.group(3))) is not None


def form(line):
    m = LITERAL.match(line)
    if not m:
        return None
    body = m.group(3).rstrip()
    member = re.findall(r"\.(m_[a-z_]+) = ", body)
    last = member[-1] if member else "?"
    tail = body[body.rfind("." + last + " = ") + len(last) + 4:].strip() if member else body
    if tail.startswith('"'):
        init = "string literal"
    elif re.fullmatch(r"\{\s*\}", code(tail)):
        init = "{}"
    elif tail.startswith("{"):
        init = "brace list"
    else:
        init = "scalar"
    return "%s, .%s = %s" % (m.group(1), last, init)


def declaration(line):
    m = LITERAL.match(line)
    return "static const %s %s;\n" % (m.group(1), m.group(2))


NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_]*")


STATIC = re.compile(r"^static [^(=]*?([A-Za-z_][A-Za-z0-9_]*) = (.*);\s*$")


def reachable(lines):
    """The (1-based) numbers of the one-line static object definitions (the literal objects and
    the pointers to them) that a line of another kind (a function, a declaration) names, closed
    under the names in the reachable definitions."""
    static = {}
    for i, line in enumerate(lines):
        m = STATIC.match(line)
        if m:
            static[m.group(1)] = i
    seen = set()
    todo = []
    for i, line in enumerate(lines):
        if not STATIC.match(line):
            todo.extend(n for n in NAME.findall(code(line)) if n in static)
    while todo:
        n = todo.pop()
        if n in seen:
            continue
        seen.add(n)
        m = STATIC.match(lines[static[n]])
        todo.extend(k for k in NAME.findall(code(m.group(2))) if k in static)
    return {static[n] + 1 for n in seen}


def label(path):
    """The module of .lake/build/ir/<M>.c, else the file name."""
    k = path.find(".lake/build/ir/")
    if k >= 0 and path.endswith(".c"):
        return path[k + len(".lake/build/ir/"):-2].replace("/", ".")
    return os.path.basename(path)


def run(ccomp, flags, path):
    out = subprocess.run([ccomp, "-S"] + flags.split() + [path, "-o", path + ".s"], capture_output=True, text=True)
    return out.returncode, out.stdout + out.stderr


def main():
    if len(sys.argv) < 5:
        sys.stderr.write(__doc__)
        return 2
    ccomp, flags, out = sys.argv[1:4]
    files = sys.argv[4:]
    bad = 0
    rows = []
    messages = {}
    lines_of = {}
    for path in files:
        lines = open(path).readlines()
        lines_of[path] = list(lines)
        literal_forms = {}
        for line in lines:
            f = form(line)
            if f:
                literal_forms[f] = literal_forms.get(f, 0) + 1
        rejected = {}
        runs = 0
        with tempfile.TemporaryDirectory() as d:
            copy = os.path.join(d, os.path.basename(path))
            while True:
                open(copy, "w").writelines(lines)
                runs += 1
                code, text = run(ccomp, flags, copy)
                if code == 0:
                    break
                if runs > len(lines):
                    print("%s: still rejected after %d runs" % (path, runs))
                    bad += 1
                    break
                errs = []
                for l in text.splitlines():
                    m = ERROR.match(l)
                    if m and m.group(1) == copy and "warning" not in m.group(3):
                        errs.append((int(m.group(2)), m.group(3)))
                if not errs:
                    print("%s: rejected without a located error:\n%s" % (path, text))
                    bad += 1
                    break
                stop = False
                for n, msg in errs:
                    f = form(lines[n - 1])
                    if f is None:
                        print("%s:%d: error on a line that is not a literal object: %s" % (path, n, msg))
                        bad += 1
                        stop = True
                        continue
                    if lines[n - 1].startswith("static const") and lines[n - 1].endswith(";\n") and \
                            lines[n - 1] != declaration(lines[n - 1]):
                        rejected.setdefault(f, []).append(n)
                        messages.setdefault(f, msg)
                        lines[n - 1] = declaration(lines[n - 1])
                if stop:
                    break
        reach = reachable(lines_of[path])
        reach_forms = {}
        predicted = set()
        for i, line in enumerate(lines_of[path]):
            f = form(line)
            if f and i + 1 in reach:
                reach_forms.setdefault(f, []).append(i + 1)
            if f and (i + 1 in reach or empty(line)):
                predicted.add(i + 1)
        got = {n for ns in rejected.values() for n in ns}
        for n in sorted(got - predicted):
            print("%s:%d: ccomp rejects a line that the description does not list" % (path, n))
            bad += 1
        for n in sorted(predicted - got):
            print("%s:%d: the description lists a line that ccomp accepts" % (path, n))
            bad += 1
        rows.append((path, runs, literal_forms, rejected, reach_forms))
    forms = sorted({f for _, _, lf, _, _ in rows for f in lf})
    table = ["| form | ccomp's first error | " + " | ".join(label(p) for p, _, _, _, _ in rows) + " | total |",
             "|---|---|" + "---|" * (len(rows) + 1)]
    for f in forms:
        cells = [(len(rej.get(f, [])), len(rf.get(f, [])), lf.get(f, 0)) for _, _, lf, rej, rf in rows]
        tot = tuple(sum(c[i] for c in cells) for i in range(3))
        table.append("| %s | %s | " % (f, messages.get(f, "accepted")) +
                     " | ".join("%d/%d/%d" % c for c in cells + [tot]) + " |")
    table.append("")
    table.append("Each cell is (rejected lines)/(reachable lines)/(lines of that form) in that file.")
    table.append("ccomp runs per file: " + ", ".join("%s %d" % (label(p), r) for p, r, _, _, _ in rows))
    examples = {}
    for p, _, _, rej, _ in rows:
        for f, ns in rej.items():
            if f not in examples:
                examples[f] = "%s:%d: %s" % (label(p), ns[0], open(p).readlines()[ns[0] - 1].strip()[:300])
    table.append("")
    table.append("One example per rejected form:")
    for f in forms:
        if f in examples:
            table.append("- %s: `%s`" % (f, examples[f]))
    open(out, "w").write("\n".join(table) + "\n")
    # The rejected lines of each file, in the format of c7/Lines.lean.
    with open(os.path.splitext(out)[0] + ".lines", "w") as f:
        for p, _, _, rej, _ in rows:
            f.write("%s: %s\n" % (p, " ".join(str(n) for n in sorted(n for ns in rej.values() for n in ns))))
    print("\n".join(table))
    with_rejected = sum(1 for _, _, _, rej, _ in rows if rej)
    print("# c7: %d files, %d with a rejected line, %d rejected lines, %d problems" %
          (len(files), with_rejected, sum(len(ns) for _, _, _, rej, _ in rows for ns in rej.values()), bad))
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
