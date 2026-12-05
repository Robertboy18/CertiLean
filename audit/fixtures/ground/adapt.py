#!/usr/bin/env python3
# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Robert Joseph George
"""Rewrite the static object literals of Lean 4.35's `emitGroundDecl` into ISO C.

Usage: adapt.py INPUT.c > OUTPUT.c

Every line `static const T NAME = {...};` whose type T is one of the five `lean.h` object types
with a flexible array member (FAM) is rewritten as follows; every other line is copied unchanged.

* The FAM is initialized with n > 0 elements: the object gets the type `T_n`, the structure with
  the members of T in the same order whose last member is an array of n elements of the FAM's
  element type, declared (once per T and n) before its first use with a `_Static_assert` that the
  array is at the offset of the FAM. For `lean_string_object`, n is `m_size` (the UTF-8 bytes of
  the literal and its terminating zero). The initializer is unchanged.
* The FAM is initialized with `{}` (no element): the designator `.m = {}` is dropped and the
  object keeps the type T, whose FAM then has no element.

Under GNU C (which allows initialized FAMs) the object of the input is the structure with the FAM
sized to its initializer, so it has the bytes of the object of the output.
"""

import re
import sys

# The members of each lean.h type before its FAM, the FAM's element type and its name.
LAYOUTS = {
    "lean_ctor_object": (["lean_object m_header;"], "lean_object *", "m_objs"),
    "lean_array_object": (
        ["lean_object m_header;", "size_t m_size;", "size_t m_capacity;"],
        "lean_object *", "m_data"),
    "lean_sarray_object": (
        ["lean_object m_header;", "size_t m_size;", "size_t m_capacity;"],
        "uint8_t", "m_data"),
    "lean_string_object": (
        ["lean_object m_header;", "size_t m_size;", "size_t m_capacity;", "size_t m_length;"],
        "char", "m_data"),
    "lean_closure_object": (
        ["lean_object m_header;", "void * m_fun;", "uint16_t m_arity;", "uint16_t m_num_fixed;"],
        "lean_object *", "m_objs"),
}

STATIC = re.compile(r"^static const (lean_\w+_object) (\w+) = (\{.*\});$")


def top_level_elements(text):
    """The number of top-level comma-separated elements of a brace list's contents."""
    if not text.strip():
        return 0
    depth = 0
    count = 1
    for char in text:
        if char in "({[":
            depth += 1
        elif char in ")}]":
            depth -= 1
        elif char == "," and depth == 0:
            count += 1
    return count


def adapt_line(line, declared, output):
    match = STATIC.match(line)
    if not match or match.group(1) not in LAYOUTS:
        output.append(line)
        return
    type_name, name, initializer = match.groups()
    members, element, fam = LAYOUTS[type_name]
    designator = f", .{fam} = "
    start = initializer.rfind(designator)
    if start < 0:
        sys.exit(f"adapt.py: no initializer of {fam} in: {line}")
    if type_name == "lean_string_object":
        size = re.search(r"\.m_size = (\d+)", initializer)
        count = int(size.group(1))
    else:
        body = initializer[start + len(designator):]
        if not body.startswith("{"):
            sys.exit(f"adapt.py: {fam} is not a brace list in: {line}")
        depth = 0
        for index, char in enumerate(body):
            depth += char == "{"
            depth -= char == "}"
            if depth == 0:
                break
        count = top_level_elements(body[1:index])
    if count == 0:
        rest = initializer[start + len(designator):]
        closing = rest.index("}") + 1
        output.append(f"static const {type_name} {name} = "
                      f"{initializer[:start]}{rest[closing:]};")
        return
    fixed = f"{type_name}_{count}"
    if fixed not in declared:
        declared.add(fixed)
        output.append("typedef struct { " + " ".join(members) +
                      f" {element} {fam}[{count}]; }} {fixed};")
        output.append(f"_Static_assert(offsetof({fixed}, {fam}) == offsetof({type_name}, {fam}), "
                      f"\"{fam} of {fixed} is at the offset of the flexible array member\");")
    output.append(f"static const {fixed} {name} = {initializer};")


def main():
    declared = set()
    output = []
    with open(sys.argv[1]) as source:
        for line in source.read().split("\n"):
            adapt_line(line, declared, output)
    sys.stdout.write("\n".join(output))


if __name__ == "__main__":
    main()
