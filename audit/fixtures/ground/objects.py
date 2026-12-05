#!/usr/bin/env python3
# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Robert Joseph George
"""Print the bytes of the static string objects of a `clightgen` output.

Usage: objects.py FILE.v

For every global variable `v_NAME` of FILE.v whose initializer list consists of `Init_int8`,
`Init_int16`, `Init_int32`, `Init_int64` and `Init_space` items only and whose name ends in
`_value` (the static object literals of `emitGroundDecl`), prints `NAME: b0 b1 ...`, the bytes
that CompCert's initial memory stores in its block (little-endian; `Init_space n` is n zero
bytes), which is what `Genv.store_init_data` writes.
"""

import re
import sys

ITEM = re.compile(r"Init_(int8|int16|int32|int64|space) \(?(?:Int64\.repr |Int\.repr )?\(?(-?\d+)\)?\)?")
WIDTH = {"int8": 1, "int16": 2, "int32": 4, "int64": 8}


def main():
    text = open(sys.argv[1]).read()
    for match in re.finditer(r"Definition v_(\w+_value) := \{\|\s*gvar_info := [^;]*;\s*"
                             r"gvar_init := \((.*?)nil\);", text, re.S):
        name, items = match.groups()
        if "Init_addrof" in items or "Init_float" in items:
            continue
        data = []
        for kind, value in ITEM.findall(items):
            value = int(value)
            if kind == "space":
                data += [0] * value
            else:
                width = WIDTH[kind]
                data += list((value % (1 << (8 * width))).to_bytes(width, "little"))
        print(f"{name}: {' '.join(map(str, data))}")


if __name__ == "__main__":
    main()
