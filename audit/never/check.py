#!/usr/bin/env python3
"""Check names.tsv, the names of the census that can never be proved, against a Lean release.

    python3 audit/never/check.py [--census census.tsv] [PREFIX]

PREFIX is the directory of the release (default: `lean --print-prefix`). The script reads the tables that Lean ships
with each module of Init and Std, `.olean` for the declarations and `.ir` for the compiled ones, and runs no Lean. A name
with `no code of its own` has to be declared and not compiled. Where the reason says so, it has to be marked
`noncomputable`, and the function that compiled code calls instead has to be the one of Lean's own table (`@[csimp]`)
and compiled. A name that is `not in Lean 4.37` must not be declared, and the new name in its reason has to be.
The numbers of both kinds have to be those of docs/COVERAGE.md.

With the published table of the census (docs/COVERAGE.md has the link), the list has to be the names that the census
counts as `never`, and what it says about the entries of the other functions has to be right.

The exit status is 1 when something does not hold. That is so for Lean 4.36.0, which has many of the names.
"""

import argparse
import csv
import os
import re
import struct
import subprocess
import sys
from pathlib import Path

NAMES = Path(__file__).resolve().parent / "names.tsv"
NO_CODE, ABSENT = "no code of its own", "not in Lean 4.37"
COUNTS = {NO_CODE: 103, ABSENT: 144}  # as docs/COVERAGE.md says


class Module:
    """The data of one module: objects that point to each other, in one or more files with their base addresses."""

    def __init__(self, stem, ends):
        self.parts = []
        for path in (stem + end for end in ends if os.path.exists(stem + end)):
            with open(path, "rb") as f:
                data = f.read()
            self.parts.append((struct.unpack_from("<Q", data, 80)[0], data))
        # The address of the root object comes after the base address, in format 4 with one field between them.
        self.root = struct.unpack_from("<Q", data, 96 if data[5] >= 4 else 88)[0]
        self.names = {1: ()}

    def at(self, a):
        return next((data, a - base) for base, data in self.parts if base <= a < base + len(data))

    def fields(self, a):
        data, o = self.at(a)
        return struct.unpack_from(f"<{data[o + 6]}Q", data, o + 8)

    def array(self, a):
        data, o = self.at(a)
        return struct.unpack_from(f"<{struct.unpack_from('<Q', data, o + 8)[0]}Q", data, o + 24)

    def name(self, a):
        if a not in self.names:
            data, o = self.at(a)
            prefix, last = struct.unpack_from("<2Q", data, o + 8)
            if data[o + 7] == 1:
                text, t = self.at(last)
                last = text[t + 32:t + 31 + struct.unpack_from("<Q", text, t + 8)[0]].decode()
            else:
                last = str(last >> 1)
            self.names[a] = self.name(prefix) + (last,)
        return self.names[a]

    def show(self, a):
        return ".".join(self.name(a))


class Release:
    """What the modules of Init and Std declare, compile, mark `noncomputable` and replace in compiled code."""

    def __init__(self, prefix):
        self.modules, self.declared, self.compiled, self.noncomputable, self.replaced = tables(prefix)


def tables(prefix):
    """The number of modules of Init and Std, their declarations, their compiled declarations, those marked
    `noncomputable`, and the function that compiled code calls instead of each one with a `@[csimp]` theorem."""
    lib = os.path.join(prefix, "lib/lean")
    declared, compiled, noncomputable, replaced, modules = set(), set(), set(), {}, 0
    for top in ("Init", "Std"):
        for folder, _, files in [(lib, [], [top + ".olean"])] + list(os.walk(os.path.join(lib, top))):
            for stem in (os.path.join(folder, f[:-6]) for f in files if f.endswith(".olean")):
                m, modules = Module(stem, (".olean", ".olean.server", ".olean.private")), modules + 1
                root = m.fields(m.root)
                declared.update(m.show(a) for a in m.array(root[1]) + m.array(root[3]))
                for table, entries in map(m.fields, m.array(root[4])):
                    if m.show(table) == "Lean.noncomputableExt":
                        noncomputable.update(map(m.show, m.array(entries)))
                    elif m.show(table) == "Lean.Compiler.CSimp.ext":
                        for entry in m.array(entries):
                            source, target, _ = map(m.show, m.fields(m.fields(entry)[0]))
                            replaced[source] = target
                if os.path.exists(stem + ".ir"):
                    m = Module(stem, (".ir.sig", ".ir"))
                    for table, entries in map(m.fields, m.array(m.fields(m.root)[4])):
                        if m.show(table) == "Lean.IR.declMapExt":
                            compiled.update(m.show(m.fields(x)[0]) for x in m.array(entries))
    return modules, declared, compiled, noncomputable, replaced


def plain(name):
    """A name without the quotes of its unusual parts."""
    return name.replace("«", "").replace("»", "")


def other(row):
    """The function that compiled code calls instead of the one of this row, or its new name, and what the reason says
    of it. None when the reason names no other function."""
    m = re.search(r"(Compiled code calls|the compiler puts|It is now) (\S+?),? (?:instead|in its place|which)", row["reason"])
    return m and (m.group(1), plain(m.group(2)))


def wrong(row, lean):
    """What does not hold of this row in the release `lean`, or None."""
    name, reason = plain(row["name"]), row["reason"]
    # Lean makes a helper `match_1.splitter` on demand, as long as it has the pattern match `match_1`.
    there = name in lean.declared or name.endswith(".splitter") and name[:-len(".splitter")] in lean.declared
    if row["reason_class"] not in COUNTS:
        return f"unknown class {row['reason_class']}"
    if there != (row["reason_class"] == NO_CODE):
        return f"it is {'' if there else 'not '}declared"
    if name in lean.compiled:
        return "it is compiled"
    if "marks it noncomputable" in reason and name not in lean.noncomputable:
        return "it is not marked noncomputable"
    how, target = other(row) or (None, None)
    if how == "Compiled code calls" and lean.replaced.get(name) != target:
        return f"compiled code calls {lean.replaced.get(name, 'no other function')} instead, not {target}"
    if target and target not in (lean.declared if how == "It is now" else lean.compiled):
        return f"{target} is not in the release"
    return None


def not_as_in(census, rows):
    """What the list says otherwise than the census: the names that count as `never`, and which of the functions that
    the reasons name have an entry of their own."""
    names = {plain(r["name"]): r["now"] for r in census}
    never, listed = {n for n, now in names.items() if now == "never"}, {plain(r["name"]) for r in rows}
    out = [f"{n}: the census does not count it as `never`" for n in sorted(listed - never)]
    out += [f"{n}: the census counts it as `never`, and it is not on the list" for n in sorted(never - listed)]
    for r in rows:
        if other(r) and (other(r)[1] in names) != ("has its own entry" in r["reason"]):
            out.append(f"{r['name']}: {other(r)[1]} is {'' if other(r)[1] in names else 'not '}in the census")
    return out


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("prefix", nargs="?", help="the directory of the release (default: `lean --print-prefix`)")
    parser.add_argument("--census", type=Path, help="the published table of the census")
    args = parser.parse_args()
    prefix = args.prefix or subprocess.run(["lean", "--print-prefix"], capture_output=True, text=True, check=True).stdout.strip()
    if not os.path.exists(os.path.join(prefix, "lib/lean/Init.olean")):
        sys.exit(f"{prefix} is not the directory of a Lean release")
    lean = Release(prefix)

    def table(path):
        with path.open(newline="", encoding="utf-8") as f:
            return list(csv.DictReader(f, delimiter="\t", quoting=csv.QUOTE_NONE))

    rows = table(NAMES)
    print(f"{lean.modules} modules, {len(lean.declared)} declarations, {len(lean.compiled)} compiled")
    bad = [f"{r['name']}: {why}" for r in rows if (why := wrong(r, lean))]
    for why, count in COUNTS.items():
        have = len({r["name"] for r in rows if r["reason_class"] == why})
        print(f"{why}: {have} names")
        bad += [] if have == count else [f"{why}: docs/COVERAGE.md says {count} names, the list has {have}"]
    if args.census:
        census = table(args.census)
        bad += not_as_in(census, rows)
        now = {plain(r["name"]): r["now"] for r in census}
        calls = [now[t] for r in rows if other(r) and other(r)[0] == "Compiled code calls" and (t := other(r)[1]) in now]
        print(f"{len(calls)} of the functions that compiled code calls instead are in the census, {calls.count('green')} of them green")
    if bad:
        sys.exit("\n".join([*bad[:20], f"{len(bad)} statements do not hold"]))
    print("the list holds")


if __name__ == "__main__":
    main()
