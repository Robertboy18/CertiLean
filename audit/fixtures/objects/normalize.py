# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Robert Joseph George
"""Print the object composites and layouts that clightgen gives layouts.c.

Usage: normalize.py layouts.v

layouts.v is clightgen's output for layouts.c (audit/fixtures/README.md, "Object structures").
clightgen names the anonymous structures of lean.h by numbers (`__888`); this script names every
composite by the typedef name T whose witness `witness_T` points to it. For each type T of
layouts.c, in the order of layouts.c, it prints

    composite T: Composite _T Struct (MEMBERS :: nil) noattr
    layout T: SIZE ALIGNMENT OFFSET...

the composite definition of T with clightgen's notation on one line, every composite named by its
typedef name with a leading `_` as clightgen prints identifiers, and the values of layout_T
(sizeof, _Alignof and the offsets of the members that are not bit fields). Layouts.lean prints the
same lines for the composites of `ToClight.Objects`.
"""

import re
import sys


def gvar(text, name):
    """The body of clightgen's `Definition v_NAME := {| ... |}.`, or None."""
    match = re.search(r"Definition v_" + re.escape(name) + r" := \{\|(.*?)\|\}\.", text, re.S)
    return match.group(1) if match else None


def main():
    text = open(sys.argv[1]).read()
    types = re.findall(r"Definition _witness_(\w+) : ident", text)
    renaming = {}
    for type_name in types:
        body = gvar(text, "witness_" + type_name)
        match = re.search(r"gvar_info := \(tptr \(Tstruct (\w+) noattr\)\);", body or "")
        if not match:
            sys.exit(f"normalize.py: no composite for witness_{type_name}")
        renaming[match.group(1)] = "_" + type_name
    order = [line.split("*")[0].strip()
             for line in open(sys.argv[1].replace(".v", ".c")).read().splitlines()
             if re.match(r"\w+ \*witness_\w+;", line)]
    block = re.search(r"Definition composites : list composite_definition :=\s*\((.*?)\)\.\n",
                      text, re.S)
    if not block:
        sys.exit("normalize.py: no composite definitions")
    flat = " ".join(block.group(1).split())
    flat = re.sub(r"\b(__\d+|_lean_\w+)\b",
                  lambda match: renaming.get(match.group(1), match.group(1)), flat)
    if not flat.endswith(" :: nil"):
        sys.exit("normalize.py: unexpected end of the composite definitions")
    composites = {}
    for composite in re.split(r" :: (?=Composite )", flat[: -len(" :: nil")]):
        name = composite.split()[1]
        composites[name] = composite
    for type_name in order:
        composite = composites.get("_" + type_name)
        if composite is None:
            sys.exit(f"normalize.py: no composite definition for {type_name}")
        print(f"composite {type_name}: {composite}")
        body = gvar(text, "layout_" + type_name)
        values = re.findall(r"Init_int64 \(Int64\.repr (-?\d+)\)", body or "")
        if not values:
            sys.exit(f"normalize.py: no values for layout_{type_name}")
        print(f"layout {type_name}: {' '.join(values)}")


main()
