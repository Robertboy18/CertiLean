#!/usr/bin/env python3
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
"""Check the one Print Assumptions block of a Rocq log against a list of trusted
assumptions: the check fails on every other assumption.

usage: check_assumptions.py TRUSTED LOG (fail|report) [LOCATE]
       check_assumptions.py --locate-queries TRUSTED LOG MODULE

TRUSTED has one entry per line, the name as Rocq prints it and its reason; '#'
lines are comments.  LOG is the log of a file with exactly one Print
Assumptions command.  Every axiom and every flag line ("X relies on
definitional UIP.", "X relies on an unsafe hierarchy.", and any other
"relies on" line) is an assumption; a flag is listed as "X@<kind>", the kind
without its article and with '-' for spaces ("X@definitional-UIP",
"X@unsafe-hierarchy"), and TRUSTED lists a flag the same way; a flag whose
long name Rocq wraps (the name alone on its line, then "relies on ..." on the
next line, indented or not) is the same flag.  A section
variable (the entries under "Section Variables:", which Rocq prints before
"Axioms:" in the same block) is an assumption "X@section-variable:T", with
its type T as Rocq prints it, each run of white space one space: TRUSTED
approves the name and the type together.  Rocq 9.2 prints a section variable
on two lines, the name alone and then ": T" (printer.ml prints each entry as
name, a break and ": T" in a vertical box); the one-line form "X : T" is read
too, and a type that Rocq wraps continues on indented lines.  TRUSTED's
entry is its first word, so a variable whose type prints with a space is
always reported (name the type with a Definition to approve it).  Any
other line of the block that the script does not know is an assumption too,
so nothing passes unread.  The script prints every assumption not in TRUSTED
(sorted) and, in fail mode, exits 1 if there is one.

Import flags under a module alias.  A file with "Module L :=
Bridge.ImportStep." names the import's inductives Bridge.<File>.L.X, and
Print Assumptions prints a flag of such a name (ToneOfCompose.L.True) where
TRUSTED has the same kernel declaration under ImportStep.X.  The second form
prints a Rocq file that Requires Bridge.MODULE and runs "Locate <name>." for
every flag of LOG not in TRUSTED; LOCATE is the log of that file.  Rocq's
Locate prints "Inductive Bridge.F.L.X (syntactically equal to
Bridge.ImportStep.X)" when the name is an alias of another kernel name: the
canonical kernel name, which is how the kernel identifies the declaration.
The first form then accepts a flag N@kind not in TRUSTED only if LOCATE
resolves N to exactly one located object, that object is syntactically
equal to C, and C without its leading "Bridge." is in TRUSTED as a flag of
the same kind.  A suffix match of names is never enough; only flags are
accepted this way (an axiom or parameter not in TRUSTED is printed, and in
fail mode fails the check); every accepted alias is printed with its
canonical name.
"""
import re
import sys


def read_trusted(trusted_path):
    trusted = set()
    for line in open(trusted_path, encoding="utf-8"):
        line = line.strip()
        if line and not line.startswith("#"):
            trusted.add(line.split()[0])
    return trusted


def is_flag(a):
    return "@" in a and "@section-variable:" not in a and not a.startswith("unparsed line: ")


def located(locate_path):
    """The objects of a Locate log: (full path, canonical kernel name)."""
    text = " ".join(l.strip() for l in open(locate_path, encoding="utf-8"))
    objs = set()
    for m in re.finditer(r"\b(?:Inductive|Constructor|Constant)\s+(\S+?)(\s+\(syntactically equal to\s+(\S+?)\))?(?=\s|$)",
                         text):
        objs.add((m.group(1), m.group(3) or m.group(1)))
    return objs


def main():
    if sys.argv[1] == "--locate-queries":
        trusted_path, log_path, module = sys.argv[2:5]
        trusted = read_trusted(trusted_path)
        found = assumptions(log_path)
        print(f"Require Bridge.{module}.")
        for a in sorted(set(found)):
            if is_flag(a) and a not in trusted:
                print(f"Locate {a.split('@')[0]}.")
        return
    trusted_path, log_path, mode = sys.argv[1:4]
    trusted = read_trusted(trusted_path)
    found = assumptions(log_path)
    objs = located(sys.argv[4]) if len(sys.argv) > 4 else []
    aliases = {}
    for a in sorted(set(found)):
        if not is_flag(a) or a in trusted:
            continue
        name, kind = a.split("@", 1)
        hits = [(full, canon) for full, canon in objs if full == "Bridge." + name or full.endswith("." + name)]
        if len(hits) == 1 and hits[0][0] != hits[0][1] and hits[0][1].startswith("Bridge."):
            short = hits[0][1][len("Bridge."):]
            if f"{short}@{kind}" in trusted:
                aliases[a] = (hits[0][0], hits[0][1], f"{short}@{kind}")
    extra = sorted(set(a for a in found if a not in trusted and a not in aliases))
    print(f"{log_path}: {len(set(found))} assumptions, {len(extra)} not in {trusted_path}"
          f" ({len(aliases)} import flags under a module alias, each Located as syntactically equal to a listed flag)")
    for a in extra:
        print(f"  {a}")
    for a in sorted(aliases):
        full, canon, short = aliases[a]
        print(f"  alias {a} = {short} (Locate: {full} syntactically equal to {canon})")
    if extra and mode == "fail":
        sys.exit(1)


def assumptions(log_path):
    lines = [l.rstrip("\n") for l in open(log_path, encoding="utf-8")]
    heads = ("Section Variables:", "Axioms:", "Closed under the global context")
    starts = [i for i, l in enumerate(lines) if l in heads]
    # "Section Variables:" followed by "Axioms:" is one block.
    starts = [i for k, i in enumerate(starts)
              if not (lines[i] == "Axioms:" and k > 0 and lines[starts[k - 1]] == "Section Variables:")]
    if len(starts) != 1:
        print(f"{log_path}: expected one Print Assumptions block, found {len(starts)}")
        sys.exit(1)
    found = []
    section = lines[starts[0]] == "Section Variables:"
    block = lines[starts[0] + 1:] if lines[starts[0]] != heads[2] else []
    i = 0
    while i < len(block):
        l = block[i]
        i += 1
        if section and l == "Axioms:":
            section = False
            continue
        if not l or l.startswith("TIME_"):
            continue
        if l[0].isspace():
            continue  # the rest of the type of the axiom above
        m = re.fullmatch(r"(\S+) relies on (.+)\.", l)
        # A flag whose name is too long for the line: Rocq prints the name alone and
        # "relies on ..." on the next line, indented or not; the two lines are one flag.
        w = re.fullmatch(r"\s*relies on (.+)\.", block[i]) if not m and i < len(block) and re.fullmatch(r"\S+", l) else None
        if m or w:
            name, kind = (m.group(1), m.group(2)) if m else (l, w.group(1))
            found.append(f"{name}@{re.sub(r'^(an?|the) ', '', kind).replace(' ', '-')}")
            i += 1 if w else 0
            continue
        m = re.fullmatch(r"(\S+) :( .*)?", l)
        # A section variable in Rocq 9.2's form: the name alone, then ": T" on the next line.
        v = re.fullmatch(r":( .*)?", block[i]) if section and not m and i < len(block) and re.fullmatch(r"\S+", l) else None
        if section and (m or v):
            name, ty = (m.group(1), m.group(2)) if m else (l, v.group(1))
            i += 1 if v else 0
            ty = [ty or ""]
            while i < len(block) and block[i][:1].isspace():
                ty.append(block[i])  # the type wraps onto indented lines
                i += 1
            found.append(f"{name}@section-variable:{' '.join(' '.join(ty).split())}")
            continue
        if m:
            found.append(m.group(1))
            continue
        found.append(f"unparsed line: {l}")
    return found


if __name__ == "__main__":
    main()
