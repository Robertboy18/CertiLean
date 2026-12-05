#!/usr/bin/env python3
# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Authors: Robert Joseph George
"""Check that CompCert-compiled code reads no `_Bool` result returned by another compiler.

CompCert 3.18 for x86-64 renormalizes the result of a call only when its type is an 8- or 16-bit
integer type: `return_value_needs_normalization` (`x86/Conventions1.v:461`) has had no `Xbool`
case since 3.15, so the caller uses all of `%eax` as the `_Bool`. The x86-64 System V ABI defines
only the low 8 bits of a `_Bool` result, and gcc and clang set only `%al` (`sete %al`). A `bool`
function compiled by the system C compiler, or by the C++ runtime, and called from
CompCert-compiled code can therefore be read as true when it returned false
(audit/compcert/README.md, "A `_Bool` result").

    python3 audit/compcert/check_bool_results.py [--include DIR] [FILE ...]

DIR is the include directory of the toolchain (default: that of `lean --print-prefix` run in the
repository root, whose `lean-toolchain` selects Lean 4.35.0). The
prototypes of lean.h and of audit/compcert/lean_inline_exports.c are read with `gcc -aux-info`.
Always checked:

1. The out-of-line functions of lean.h (`extern`, defined by the C++ runtime) with a result of
   fewer than 32 bits are exactly those of `RUNTIME_RESULTS`, with those result types: a new one
   fails until it is classified here.
2. lean_inline_exports.c defines each of its functions under the name (asm label) of a
   `static inline` lean.h function, with no `_Bool` result, with `unsigned int`, `int` or
   `uint32_t` (0 or 1 in all of `%eax`) when that function returns `_Bool`, and with the lean.h
   result type when that type has fewer than 32 bits otherwise.
3. The Lean sources of the generator (LeanCodegen, LeanCodegenCertify) name no out-of-line
   lean.h function with a `_Bool` result, and each `static inline` lean.h function with a `_Bool`
   result that they name is defined in lean_inline_exports.c or is in `internalNames`
   (LeanCodegen/Runtime/Header/Data.lean) or `transparentNames`
   (LeanCodegen/Runtime/Header/Main.lean), whose Clight bodies are part of the program.

Each FILE ending in `.o` is an object file compiled by CompCert: none of its undefined symbols
(`nm -u`) is a lean.h function with a `_Bool` result that lean_inline_exports.c does not define.
Each FILE ending in `.s` is CompCert's assembly: every `call` or `jmp` of a function that the
file does not define, and whose definition (lean_inline_exports.c, else lean.h) has a result of
fewer than 32 bits, is a `call` followed by the extension of `%al` or `%ax` that CompCert emits
for that type (a `_Bool` in the Clight declaration would have none). The exit status is 1 if a
check fails.
"""

import argparse
import glob
import os
import re
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
EXPORTS = os.path.join(HERE, "lean_inline_exports.c")

# The out-of-line lean.h functions of Lean 4.35.0 whose result has fewer than 32 bits.
RUNTIME_RESULTS = {
    "_Bool": [
        "lean_sarray_eq_cold", "lean_string_eq_cold", "lean_string_lt",
        "lean_io_check_canceled_core", "lean_nat_big_eq", "lean_nat_big_le", "lean_nat_big_lt",
        "lean_int_big_eq", "lean_int_big_le", "lean_int_big_lt", "lean_int_big_nonneg",
    ],
    "uint8_t": [
        "lean_string_compare", "lean_string_memcmp", "lean_slice_dec_lt",
        "lean_io_get_task_state_core", "lean_uint8_of_big_nat", "lean_float_isnan",
        "lean_float_isfinite", "lean_float_isinf", "lean_float32_isnan", "lean_float32_isfinite",
        "lean_float32_isinf", "lean_name_eq", "lean_uint8_once_cold",
    ],
    "uint16_t": ["lean_uint16_of_big_nat", "lean_uint16_once_cold"],
    "int8_t": ["lean_int8_of_big_int"],
    "int16_t": ["lean_int16_of_big_int"],
}

# The instruction CompCert emits after a call whose result type needs normalization.
EXTENSIONS = {
    "uint8_t": r"movzbl\s+%al,", "unsigned char": r"movzbl\s+%al,",
    "int8_t": r"movsbl\s+%al,", "signed char": r"movsbl\s+%al,", "char": r"movsbl\s+%al,",
    "uint16_t": r"movzwl\s+%ax,", "unsigned short": r"movzwl\s+%ax,",
    "int16_t": r"movswl\s+%ax,", "short": r"movswl\s+%ax,",
}
NARROW = set(EXTENSIONS) | {"_Bool"}
WIDE_BOOL = {"unsigned int", "int", "uint32_t"}

PROTOTYPE = re.compile(r"/\* (\S+):(\d+):\w+ \*/ (?:(extern|static) )?(.+?) ?\b(\w+) \(")


def prototypes(include):
    """The functions declared or defined in lean_inline_exports.c and the headers it includes:
    name -> (file:line, storage, result type), from `gcc -aux-info`."""
    with tempfile.TemporaryDirectory() as work:
        aux = os.path.join(work, "exports.aux")
        subprocess.run(["gcc", "-I", include, "-aux-info", aux, "-fsyntax-only", EXPORTS],
                       check=True)
        found = {}
        for line in open(aux):
            match = PROTOTYPE.match(line)
            if match:
                path, number, storage, result, name = match.groups()
                found[name] = ("%s:%s" % (os.path.basename(path), number),
                               storage or "", result.strip())
        return found


def wrappers(found):
    """The functions of lean_inline_exports.c: asm label -> (C name, result type)."""
    text = re.sub(r"/\*.*?\*/", " ", open(EXPORTS).read(), flags=re.S)
    labels = re.findall(r"\b(\w+)\s*\([^()]*\)\s*__asm__\s*\(\s*\"(\w+)\"\s*\)", text)
    return {label: (name, found[name][2]) for name, label in labels}


def literal_names(directories):
    """The `lean_` names in string literals of the Lean sources: name -> files."""
    names = {}
    for directory in directories:
        for path in glob.glob(os.path.join(ROOT, directory, "**", "*.lean"), recursive=True):
            for name in set(re.findall(r"\"(lean_\w+)\"", open(path).read())):
                names.setdefault(name, []).append(os.path.relpath(path, ROOT))
    return names


def name_list(path, definition):
    text = open(os.path.join(ROOT, path)).read()
    match = re.search(r"def %s : List String := \[(.*?)\]" % definition, text, re.S)
    if match is None:
        return None
    return re.findall(r"\"(\w+)\"", match.group(1))


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--include", help="the toolchain's include directory")
    parser.add_argument("files", nargs="*", help="CompCert object (.o) and assembly (.s) files")
    options = parser.parse_args()
    include = options.include
    if include is None:
        prefix = subprocess.run(["lean", "--print-prefix"], check=True, capture_output=True,
                                text=True, cwd=ROOT).stdout.strip()
        include = os.path.join(prefix, "include")
    found = prototypes(include)
    header = {name: entry for name, entry in found.items() if entry[0].startswith("lean.h:")}
    wrapped = wrappers(found)
    failures = []

    # 1. The out-of-line narrow results of lean.h.
    expected = {name: result for result, names in RUNTIME_RESULTS.items() for name in names}
    actual = {name: entry[2] for name, entry in header.items()
              if entry[1] == "extern" and entry[2] in NARROW}
    for name in sorted(set(expected) | set(actual)):
        if expected.get(name) != actual.get(name):
            failures.append("lean.h: %s has result %s, RUNTIME_RESULTS says %s"
                            % (name, actual.get(name), expected.get(name)))
    print("out-of-line lean.h functions with a result of fewer than 32 bits: %d (%s)"
          % (len(actual), ", ".join("%d %s" % (len(v), k) for k, v in RUNTIME_RESULTS.items())))

    # 2. The definitions of lean_inline_exports.c.
    for label, (name, result) in sorted(wrapped.items()):
        entry = header.get(label)
        if entry is None or entry[1] != "static":
            failures.append("lean_inline_exports.c: %s is not a static inline lean.h function"
                            % label)
            continue
        if result == "_Bool":
            failures.append("lean_inline_exports.c: %s (%s) has a _Bool result" % (label, name))
        elif entry[2] == "_Bool" and result not in WIDE_BOOL:
            failures.append("lean_inline_exports.c: %s (%s) returns %s for a _Bool"
                            % (label, name, result))
        elif entry[2] in NARROW and entry[2] != "_Bool" and result != entry[2]:
            failures.append("lean_inline_exports.c: %s (%s) returns %s, lean.h %s"
                            % (label, name, result, entry[2]))
    print("lean_inline_exports.c: %d definitions; with a _Bool result in lean.h: %s"
          % (len(wrapped), ", ".join("%s (%s)" % (label, wrapped[label][1])
                                     for label in sorted(wrapped)
                                     if header[label][2] == "_Bool") or "none"))

    # 3. The names in the generator's sources.
    internal = {}
    for path, definition in [("LeanCodegen/Runtime/Header/Data.lean", "internalNames"),
                             ("LeanCodegen/Runtime/Header/Main.lean", "transparentNames")]:
        names = name_list(path, definition)
        if names is None:
            failures.append("%s: no `def %s : List String`" % (path, definition))
        for name in names or []:
            internal[name] = "%s of %s" % (definition, path)
    named = literal_names(["LeanCodegen", "LeanCodegenCertify"])
    for name in sorted(named):
        entry = header.get(name)
        if entry is None or entry[2] != "_Bool":
            continue
        if entry[1] == "extern":
            failures.append("%s: names %s, an out-of-line lean.h function with a _Bool result"
                            % (named[name][0], name))
        elif name in wrapped:
            print("generator: %s: defined in lean_inline_exports.c with result %s"
                  % (name, wrapped[name][1]))
        elif name in internal:
            print("generator: %s: a Clight body (%s)" % (name, internal[name]))
        else:
            failures.append("%s: names %s, a _Bool lean.h function that is neither in "
                            "lean_inline_exports.c nor an internal body" % (named[name][0], name))

    def result_of(symbol):
        if symbol in wrapped:
            return wrapped[symbol][1]
        return header[symbol][2] if symbol in header else None

    # The object and assembly files.
    for path in options.files:
        if path.endswith(".o"):
            symbols = subprocess.run(["nm", "-u", path], check=True, capture_output=True,
                                     text=True).stdout.split()
            symbols = [s for s in symbols if s != "U"]
            covered, narrow = [], []
            for symbol in symbols:
                result = result_of(symbol)
                if result == "_Bool":
                    failures.append("%s: calls %s, a _Bool function compiled outside CompCert"
                                    % (path, symbol))
                elif symbol in header and header[symbol][2] == "_Bool":
                    covered.append("%s (%s)" % (symbol, result))
                elif result in NARROW:
                    narrow.append("%s (%s)" % (symbol, result))
            print("%s: %d undefined symbols; lean.h _Bool functions among them, defined in "
                  "lean_inline_exports.c: %s; with a result of fewer than 32 bits: %s"
                  % (path, len(symbols), ", ".join(covered) or "none",
                     ", ".join(narrow) or "none"))
        elif path.endswith(".s"):
            lines = [line.split("#")[0].strip() for line in open(path)]
            lines = [line for line in lines if line and not line.startswith(".")]
            defined = {line[:-1] for line in lines if re.fullmatch(r"[\w.$]+:", line)}
            checked = extended = 0
            for index, line in enumerate(lines):
                match = re.fullmatch(r"(call|jmp)\s+([\w.$]+)(@PLT)?", line)
                if match is None or match.group(2) in defined:
                    continue
                result = result_of(match.group(2))
                if result not in NARROW:
                    continue
                following = lines[index + 1] if index + 1 < len(lines) else ""
                if (match.group(1) != "call" or result == "_Bool"
                        or not re.match(EXTENSIONS[result], following)):
                    failures.append("%s: `%s` (result %s) is followed by `%s`"
                                    % (path, line, result, following))
                else:
                    extended += 1
                checked += 1
            print("%s: %d calls of external functions with a result of fewer than 32 bits, "
                  "%d of them followed by the extension of their result"
                  % (path, checked, extended))
        else:
            failures.append("%s: neither .o nor .s" % path)

    for failure in failures:
        print("FAIL " + failure)
    print("check_bool_results: %s" % ("%d failures" % len(failures) if failures else "ok"))
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
