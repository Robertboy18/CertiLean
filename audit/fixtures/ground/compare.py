#!/usr/bin/env python3
# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Robert Joseph George
"""Compare the Lean lowering of the ground statics with CompCert's initializers.

Usage: compare.py LEAN_OUTPUT WORK_DIRECTORY

LEAN_OUTPUT is what `lake env lean audit/fixtures/ground/LeanBytes.lean` prints. WORK_DIRECTORY
holds, for each module M of it, `M.c` (what `lean -c` prints for the fixture module) and
`M.adapted.v` (what `clightgen` gives for the adapted C). For every global definition of the
function section that the transparent emitter gives for M (`global` in LEAN_OUTPUT):

* its C line (`c`) must be a line of `M.c`, so the Lean lowering reads the definitions of the C
  file that Lean prints;
* when the Lean lowering gives it initializers (`lowered`), `clightgen` must give the global
  `v_NAME` initializers whose bytes and addresses (`Init_addrof _NAME ofs` as `&NAME+ofs`, in
  the order of the items) are those of the lowering followed by tail padding: zero bytes, fewer
  than 8 (the alignment of the `size_t` members of the `lean.h` object structures), up to a
  multiple of 8; when `clightgen` gives no such global and the C line is `static`, the line
  records that `clightgen` drops the unused static, and nothing is compared;
* when the Lean lowering rejects it (`not-lowered`), the line records the error and what
  `clightgen` gives, and nothing is compared.

Every global `v_l_*` of `M.adapted.v` must be a global of the function section. Prints one line
per global and exits 1 when a check fails.
"""

import re
import sys

ALIGNMENT = 8
WIDTH = {"int8": 1, "int16": 2, "int32": 4, "int64": 8, "float32": 4, "float64": 8}
INTEGER = re.compile(r"Init_(int8|int16|int32|int64) \((?:Int64|Int)\.repr \(?(-?\d+)\)?\)$")
SPACE = re.compile(r"Init_space (\d+)$")
ADDRESS = re.compile(r"Init_addrof _(\w+) \(Ptrofs\.repr \(?(-?\d+)\)?\)$")


def clightgen_globals(path):
    """The initializer items of every global variable `v_NAME` of a `clightgen` output."""
    text = open(path).read()
    result = {}
    for match in re.finditer(r"Definition v_(\w+) := \{\|\s*gvar_info := [^;]*;\s*"
                             r"gvar_init := \((.*?)nil\);", text, re.S):
        name, items = match.groups()
        result[name] = [" ".join(item.split()) for item in items.split("::") if item.strip()]
    return result


def item_tokens(item):
    """The bytes an initializer item stores (`Genv.store_init_data`), as decimal strings, and
    `&NAME+OFFSET` for an address; None for another item."""
    match = INTEGER.match(item)
    if match:
        width = WIDTH[match.group(1)]
        return [str(byte) for byte in
                (int(match.group(2)) % (1 << (8 * width))).to_bytes(width, "little")]
    match = SPACE.match(item)
    if match:
        return ["0"] * int(match.group(1))
    match = ADDRESS.match(item)
    if match:
        return [f"&{match.group(1)}+{match.group(2)}"]
    return None


def token_size(token):
    """The bytes a token stands for: 8 for an address, 1 for a byte."""
    return 8 if token.startswith("&") else 1


def describe(items):
    """A summary of `clightgen`'s initializers: their size and addresses."""
    size = 0
    addresses = []
    for item in items:
        tokens = item_tokens(item)
        if tokens is None:
            return f"initializers {items}"
        size += sum(map(token_size, tokens))
        addresses += [token.split("+")[0] for token in tokens if token.startswith("&")]
    if addresses:
        return f"{size} bytes with the addresses {' '.join(addresses)}"
    return f"{size} bytes, no address"


def read_lean_output(path):
    """The modules of LEAN_OUTPUT: name -> list of (global, C line, kind, payload)."""
    modules = {}
    current = None
    entry = None
    for line in open(path).read().splitlines():
        key, _, rest = line.partition(" ")
        if key == "module":
            current = modules.setdefault(rest, [])
        elif key == "global":
            entry = {"name": rest}
            current.append(entry)
        elif key == "c":
            entry["c"] = rest
        elif key in ("lowered", "not-lowered", "lowered-function"):
            entry["kind"] = key
            entry["payload"] = rest
    return modules


def main():
    lean_output, work = sys.argv[1], sys.argv[2]
    status = 0
    modules = read_lean_output(lean_output)
    if not modules:
        print("compare.py: LeanBytes.lean printed no module")
        return 1
    for module, entries in modules.items():
        print(f"== the Lean lowering of {module} against {module}.adapted.v")
        c_lines = set(open(f"{work}/{module}.c").read().splitlines())
        compcert = clightgen_globals(f"{work}/{module}.adapted.v")
        names = set()
        for entry in entries:
            name = entry["name"]
            names.add(name)
            prefix = f"{name}:"
            if entry.get("c") not in c_lines:
                print(f"{prefix} FAIL: the transparent emitter's line is not a line of {module}.c")
                status = 1
                continue
            items = compcert.get(name)
            if entry.get("kind") == "lowered":
                lean = entry["payload"].split()
                size = sum(map(token_size, lean))
                if items is None:
                    if entry["c"].startswith("static "):
                        print(f"{prefix} Lean lowering {size} bytes {' '.join(lean)}; clightgen: "
                              f"none (it drops the unused static)")
                    else:
                        print(f"{prefix} FAIL: lowered to {size} bytes, but clightgen gives no "
                              f"global {name}")
                        status = 1
                    continue
                data = []
                for item in items:
                    tokens = item_tokens(item)
                    if tokens is None:
                        data = None
                        break
                    data += tokens
                if data is None:
                    print(f"{prefix} FAIL: lowered to {size} bytes, but clightgen gives "
                          f"{describe(items)}")
                    status = 1
                    continue
                padding = data[len(lean):]
                total = sum(map(token_size, data))
                if (data[:len(lean)] == lean and len(padding) < ALIGNMENT
                        and all(token == "0" for token in padding) and total % ALIGNMENT == 0):
                    print(f"{prefix} Lean lowering {size} bytes {' '.join(lean)}, "
                          f"then {len(padding)} zero bytes of tail padding, = the {total} "
                          f"bytes of clightgen's initializers")
                else:
                    print(f"{prefix} FAIL: Lean lowering {' '.join(lean)} != clightgen "
                          f"{' '.join(data)}")
                    status = 1
            elif entry.get("kind") == "not-lowered":
                where = "none (it drops the unused static)" if items is None else describe(items)
                print(f"{prefix} not lowered ({entry['payload']}); clightgen: {where}")
            else:
                print(f"{prefix} FAIL: unexpected lowering {entry.get('kind')}")
                status = 1
        for name in sorted(compcert):
            if name.startswith("l_") and name not in names:
                print(f"{name}: FAIL: clightgen gives a global the function section lacks")
                status = 1
    return status


if __name__ == "__main__":
    sys.exit(main())
