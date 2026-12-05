#!/usr/bin/env python3
# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Robert Joseph George
"""Generate the runtime constants of the pinned lean.h for Lean and for Rocq, or check them.

The repository restates numeric facts of Lean 4.35's `lean.h`: the object tags, the constructor
limits, the reference-count thresholds, the small-number bounds and the x86-64 layout of the object
structures. This script computes them from `lean.h` itself and writes

* `LeanCodegen/Runtime/Header/Constants.lean` (namespace `LeanCodegen.LeanHeader`), and
* `audit/compcert/LeanHeaderConstants.v`,

each with a header naming this script and the sha256 of the `lean.h` it read.
`LeanCodegen/Runtime/Header/ConstantsAgree.lean` proves the Lean definitions that restate a
constant equal to the generated one, and `audit/compcert/LeanRuntimeContracts.v` uses the Rocq
file's definitions directly.

The values are not parsed by hand. For each entry the script writes a C program that includes
`lean.h` and prints the macro (cast to `long long` or `unsigned long long`), `offsetof` of a
structure member, `sizeof` of a structure, or the bit position of a header bit-field (found by
setting the field to all ones in a zeroed `lean_object` and reading the 64-bit image), compiles it
with the host C compiler for x86-64 LP64 (`--cc`, default `cc`; CompCert 3.18's
`--cc ccomp --cflag=-Iaudit/fixtures/compcert-include` gives the same values) and runs it. The `lean.h` line of every
macro is found by its `#define`. The script also fails when the four object tags that Lean's own
code generator writes into ground objects (`let leanStringTag := 249` and the like in the
toolchain's `Lean/Compiler/LCNF/EmitC.lean`) differ from `lean.h`.

Usage, from the repository root:

    python3 audit/fixtures/header_constants.py            # write both files
    python3 audit/fixtures/header_constants.py --check    # exit 1 on any drift

`--check` regenerates both files in memory and fails if either differs from the committed file
(a changed `lean.h`, a changed value, or a hand edit). `audit/fixtures/check_header_models.py`
runs the same check first.
"""

import argparse
import difflib
import hashlib
import os
import pathlib
import re
import subprocess
import sys
import tempfile
import textwrap

ROOT = pathlib.Path(__file__).resolve().parents[2]
LEAN_OUT = ROOT / "LeanCodegen" / "Runtime" / "Header" / "Constants.lean"
ROCQ_OUT = ROOT / "audit" / "compcert" / "LeanHeaderConstants.v"
SCRIPT = "audit/fixtures/header_constants.py"

# (C macro, kind, Lean name or None, Rocq name, description).
# kind: "nat" (printed unsigned), "int" (printed signed).
MACROS = [
    ("LeanMaxCtorTag", "nat", "maxCtorTag", "lean_max_ctor_tag",
     "the largest constructor tag; `lean_alloc_ctor` asserts `tag <= LeanMaxCtorTag`"),
    ("LeanPromise", "nat", "promiseTag", "lean_promise_tag", "the tag of a promise"),
    ("LeanClosure", "nat", "closureTag", "lean_closure_tag", "the tag of a closure"),
    ("LeanArray", "nat", "arrayTag", "lean_array_tag", "the tag of an array"),
    ("LeanStructArray", "nat", "structArrayTag", "lean_struct_array_tag",
     "the tag of a structure array"),
    ("LeanScalarArray", "nat", "scalarArrayTag", "lean_scalar_array_tag",
     "the tag of a scalar array"),
    ("LeanString", "nat", "stringTag", "lean_string_tag", "the tag of a string"),
    ("LeanMPZ", "nat", "mpzTag", "lean_mpz_tag", "the tag of a big number"),
    ("LeanThunk", "nat", "thunkTag", "lean_thunk_tag", "the tag of a thunk"),
    ("LeanTask", "nat", "taskTag", "lean_task_tag", "the tag of a task"),
    ("LeanRef", "nat", "refTag", "lean_ref_tag", "the tag of a reference"),
    ("LeanExternal", "nat", "externalTag", "lean_external_tag", "the tag of an external object"),
    ("LeanReserved", "nat", "reservedTag", "lean_reserved_tag", "the reserved tag"),
    ("LEAN_MAX_CTOR_FIELDS", "nat", "maxCtorFields", "lean_max_ctor_fields",
     "`lean_alloc_ctor` asserts `num_objs < LEAN_MAX_CTOR_FIELDS`"),
    ("LEAN_MAX_CTOR_SCALARS_SIZE", "nat", "maxCtorScalarsSize", "lean_max_ctor_scalars_size",
     "`lean_alloc_ctor` asserts `scalar_sz < LEAN_MAX_CTOR_SCALARS_SIZE`"),
    ("LEAN_CLOSURE_MAX_ARGS", "nat", "closureMaxArgs", "lean_closure_max_args",
     "the largest number of arguments of a closure call without an argument array"),
    ("LEAN_OBJECT_SIZE_DELTA", "nat", None, "lean_object_size_delta",
     "the alignment of small object sizes (`lean_align sz LEAN_OBJECT_SIZE_DELTA`)"),
    ("LEAN_MAX_SMALL_OBJECT_SIZE", "nat", None, "lean_max_small_object_size",
     "the largest size of a small object"),
    ("LEAN_LINEAR_MARK_MASK", "nat", "linearMarkMask", "lean_linear_mark_mask",
     "the linearity marker bit of `m_other`"),
    ("LEAN_RC_STICKY", "int", "rcSticky", "lean_rc_sticky",
     "once a count is at or below it, increments no longer change the count"),
    ("LEAN_RC_STICKY_DROP", "int", "rcStickyDrop", "lean_rc_sticky_drop",
     "once a count is at or below it, decrements no longer change the count"),
    ("LEAN_RC_INC_MAX", "nat", "rcIncMax", "lean_rc_inc_max",
     "the largest `n` that `lean_inc_ref_n` adds inline; it passes larger ones to "
     "`lean_inc_ref_huge_n`"),
    ("LEAN_RC_STUCK_ST", "int", "rcStuckSt", "lean_rc_stuck_st",
     "an overflowing single-threaded count ends at or below it"),
    ("LEAN_MAX_SMALL_NAT", "nat", "maxSmallNat", "lean_max_small_nat",
     "the largest natural number that `lean_box` represents (`SIZE_MAX >> 1`)"),
]

# The bit-fields of the header word: (field, Lean prefix, Rocq prefix).
BITFIELDS = [
    ("m_cs_sz", "csSz", "lean_object_m_cs_sz"),
    ("m_other", "other", "lean_object_m_other"),
    ("m_tag", "tag", "lean_object_m_tag"),
]

# Structure sizes in the order of `ToClight.Objects.typeNames`.
SIZES = ["lean_object", "lean_ctor_object", "lean_array_object", "lean_sarray_object",
         "lean_string_object", "lean_closure_object", "lean_ref_object", "lean_thunk_object",
         "lean_task_imp", "lean_task_object"]

# Member offsets in the order of `EmitC.LP64ClightContext.objectMemberOffsets`.
MEMBERS = [
    ("lean_object", "m_rc"), ("lean_ctor_object", "m_header"), ("lean_ctor_object", "m_objs"),
    ("lean_array_object", "m_size"), ("lean_array_object", "m_capacity"),
    ("lean_array_object", "m_data"), ("lean_sarray_object", "m_size"),
    ("lean_sarray_object", "m_capacity"), ("lean_sarray_object", "m_data"),
    ("lean_string_object", "m_size"), ("lean_string_object", "m_capacity"),
    ("lean_string_object", "m_length"), ("lean_string_object", "m_data"),
    ("lean_closure_object", "m_fun"), ("lean_closure_object", "m_arity"),
    ("lean_closure_object", "m_num_fixed"), ("lean_closure_object", "m_objs"),
    ("lean_ref_object", "m_value"), ("lean_thunk_object", "m_value"),
    ("lean_thunk_object", "m_closure"), ("lean_task_imp", "m_closure"),
    ("lean_task_imp", "m_head_dep"), ("lean_task_imp", "m_next_dep"),
    ("lean_task_imp", "m_prio"), ("lean_task_imp", "m_canceled"),
    ("lean_task_imp", "m_keep_alive"), ("lean_task_imp", "m_deleted"),
    ("lean_task_object", "m_value"), ("lean_task_object", "m_imp"),
]


def default_lean_h():
    toolchain = (ROOT / "lean-toolchain").read_text().strip()
    name = toolchain.replace("/", "--").replace(":", "---")
    return pathlib.Path.home() / ".elan" / "toolchains" / name / "include" / "lean" / "lean.h"


def define_lines(text):
    """The line of the `#define` of every macro of `MACROS`; fails on a missing one."""
    lines = {}
    for macro, *_ in MACROS:
        match = re.search(r"^#define\s+" + re.escape(macro) + r"\b", text, re.M)
        if match is None:
            raise SystemExit("header_constants: no #define %s in lean.h" % macro)
        lines[macro] = text.count("\n", 0, match.start()) + 1
    return lines


def struct_lines(text):
    """The line of the definition of every structure of `SIZES` (`} name;`)."""
    lines = {}
    for name in SIZES:
        match = re.search(r"^}\s*" + re.escape(name) + r"\s*;", text, re.M)
        if match is None:
            raise SystemExit("header_constants: no typedef struct %s in lean.h" % name)
        lines[name] = text.count("\n", 0, match.start()) + 1
    return lines


def c_program():
    out = ["#include <lean/lean.h>", "#include <stdio.h>", "#include <stddef.h>",
           "int main(void) {"]
    for macro, kind, *_ in MACROS:
        if kind == "nat":
            out.append('  printf("%s %%llu\\n", (unsigned long long)(%s));' % (macro, macro))
        else:
            out.append('  printf("%s %%lld\\n", (long long)(%s));' % (macro, macro))
    out.append("  union { lean_object o; unsigned long long w; } u;")
    for field, *_ in BITFIELDS:
        out.append("  u.w = 0; u.o.%s = ~0u;" % field)
        out.append('  printf("bits %s %%llu\\n", u.w);' % field)
    for name in SIZES:
        out.append('  printf("sizeof %s %%zu\\n", sizeof(%s));' % (name, name))
    for name, member in MEMBERS:
        out.append('  printf("offsetof %s.%s %%zu\\n", offsetof(%s, %s));'
                   % (name, member, name, member))
    out.append("  return 0;")
    out.append("}")
    return "\n".join(out) + "\n"


def compute(lean_h, cc, cflags):
    include = lean_h.parent.parent
    with tempfile.TemporaryDirectory() as work:
        source = pathlib.Path(work) / "constants.c"
        binary = pathlib.Path(work) / "constants"
        source.write_text(c_program())
        command = cc.split() + cflags + ["-I", str(include), "-o", str(binary), str(source)]
        result = subprocess.run(command, capture_output=True, text=True)
        if result.returncode != 0:
            raise SystemExit("header_constants: %s failed:\n%s" % (" ".join(command),
                                                                 result.stderr))
        output = subprocess.run([str(binary)], capture_output=True, text=True, check=True).stdout
    values = {}
    for line in output.splitlines():
        key, value = line.rsplit(" ", 1)
        values[key] = int(value)
    return values


def bitfield(word):
    """The lowest bit and the width of the contiguous ones of `word`."""
    low = (word & -word).bit_length() - 1
    width = bin(word).count("1")
    if word != ((1 << width) - 1) << low:
        raise SystemExit("header_constants: a header bit-field is not contiguous")
    return low, width


def facts(lean_h, cc, cflags):
    text = lean_h.read_text()
    digest = hashlib.sha256(lean_h.read_bytes()).hexdigest()
    values = compute(lean_h, cc, cflags)
    lines = define_lines(text)
    structs = struct_lines(text)
    header_line = structs["lean_object"]
    fields = {}
    for field, *_ in BITFIELDS:
        low, width = bitfield(values["bits " + field])
        if low < 32 or low + width > 64:
            raise SystemExit("header_constants: %s is not in the word at offset 4" % field)
        fields[field] = (low, width)
    if any(low % 8 for field, (low, width) in fields.items() if field != "m_cs_sz"):
        raise SystemExit("header_constants: m_other or m_tag is not byte aligned")
    return {"digest": digest, "values": values, "lines": lines, "structs": structs,
            "header_line": header_line, "fields": fields}


# The tags that Lean's own code generator writes into ground objects
# (src/lean/Lean/Compiler/LCNF/EmitC.lean, `let lean<Kind>Tag := <n>`).
EMITC_TAGS = {"leanStringTag": "LeanString", "leanClosureTag": "LeanClosure",
              "leanArrayTag": "LeanArray", "leanScalarArrayTag": "LeanScalarArray"}


def emitc_disagreements(lean_h, values):
    """The tags of the toolchain's EmitC.lean that differ from lean.h, or are missing."""
    emitc = lean_h.parents[2] / "src" / "lean" / "Lean" / "Compiler" / "LCNF" / "EmitC.lean"
    text = emitc.read_text()
    problems = []
    for name, macro in EMITC_TAGS.items():
        match = re.search(r"let\s+" + name + r"\s*:=\s*(\d+)", text)
        if match is None:
            problems.append("%s: no `let %s := ...`" % (emitc, name))
        elif int(match.group(1)) != values[macro]:
            problems.append("%s:%d: %s = %s but %s = %d in lean.h" % (
                emitc, text.count("\n", 0, match.start()) + 1, name, match.group(1), macro,
                values[macro]))
    return problems


def lean_doc(text, indent=""):
    """A Lean docstring of `text` indented by `indent`, on one line when it fits in 100 columns."""
    if len(indent + "/-- " + text + " -/") <= 100:
        return [indent + "/-- " + text + " -/"]
    # Wrap between words, never inside a code span: protect the spaces of the spans first.
    parts = text.split("`")
    protected = "`".join(part.replace(" ", "\0") if i % 2 else part
                         for i, part in enumerate(parts))
    lines = [line.replace("\0", " ")
             for line in textwrap.wrap(protected, 100, initial_indent=indent,
                                       subsequent_indent=indent)]
    return [indent + "/--"] + lines + [indent + "-/"]


def lean_fields(f):
    """The fields of `LeanHeader.Constants`: (docstring, name, type, value lines)."""
    v, lines = f["values"], f["lines"]
    hl = f["header_line"]
    fields = []
    for macro, kind, lean_name, _rocq, description in MACROS:
        if lean_name is not None:
            fields.append(("`%s` (`lean.h:%d`): %s." % (macro, lines[macro], description),
                           lean_name, "Nat" if kind == "nat" else "Int", [str(v[macro])]))
    fields.append(("`sizeof(lean_object)` (`lean.h:%d`): the size of the object header." % hl,
                   "objectSize", "Nat", [str(v["sizeof lean_object"])]))
    fields.append(("`offsetof(lean_ctor_object, m_objs)` (`lean.h:%d`): the offset of the first "
                   "object field of a constructor." % f["structs"]["lean_ctor_object"],
                   "ctorObjectsOffset", "Nat", [str(v["offsetof lean_ctor_object.m_objs"])]))
    fields.append(("The byte offset of the header word holding `m_cs_sz`, `m_other` and `m_tag` "
                   "(`lean.h:%d`)." % hl, "headerWordOffset", "Nat",
                   [str(f["fields"]["m_cs_sz"][0] // 32 * 4)]))
    for field, lean_prefix, _rocq in BITFIELDS:
        low, width = f["fields"][field]
        fields.append(("The first bit of `%s` in the header word (`lean.h:%d`)." % (field, hl),
                       lean_prefix + "Bit", "Nat", [str(low - 32)]))
        fields.append(("The width in bits of `%s` (`lean.h:%d`)." % (field, hl),
                       lean_prefix + "Width", "Nat", [str(width)]))
    items = ['("%s", %d)' % (name, v["sizeof " + name]) for name in SIZES]
    fields.append(("`sizeof` of the object structures of `lean.h`, in the order of "
                   "`ToClight.Objects.typeNames`.", "objectSizes", "List (String × Nat)",
                   ["["] + wrap(items, "    ", "]")))
    items = ['("%s", "%s", %d)' % (name, member, v["offsetof %s.%s" % (name, member)])
             for name, member in MEMBERS]
    fields.append(("`offsetof` of the members of the object structures of `lean.h`, in the order "
                   "of `EmitC.LP64ClightContext.objectMemberOffsets`.", "objectMemberOffsets",
                   "List (String × String × Nat)", ["["] + wrap(items, "    ", "]")))
    return fields


def lean_file(f):
    out = ["/-",
           "Copyright (c) 2026 Robert Joseph George. All rights reserved.",
           "Released under Apache 2.0 license as described in the file LICENSE.",
           "Authors: Robert Joseph George",
           "-/", "",
           "/-!",
           "# Runtime constants of the pinned `lean.h`", "",
           "This file is generated from `lean.h`",
           "(sha256 `%s`)." % f["digest"],
           "Do not edit it: regenerate it after a toolchain change.", "",
           "`LeanHeader.constants` holds the values of `lean.h` compiled for x86-64 LP64: the macros",
           "(`#define`, by line), the bit positions of the header bit-fields `m_cs_sz`, `m_other` and",
           "`m_tag` in the 64-bit image of `lean_object`, and `sizeof` and `offsetof` of the object",
           "structures. `LeanCodegen.Runtime.Header.ConstantsAgree` proves every definition of the",
           "repository that restates one of them equal to its field. The module imports nothing, so",
           "any module can use it.",
           "-/", "",
           "namespace LeanCodegen.LeanHeader", ""]
    fields = lean_fields(f)
    out.append("/-- The runtime constants of `lean.h` that the repository restates. -/")
    out.append("structure Constants where")
    for doc, name, ty, _value in fields:
        out.extend(lean_doc(doc, "  "))
        out.append("  %s : %s" % (name, ty))
    out.append("")
    out.append("/-- The runtime constants of the pinned `lean.h` on x86-64 LP64. -/")
    out.append("def constants : Constants where")
    for _doc, name, _ty, value in fields:
        out.append("  %s := %s" % (name, value[0]))
        out.extend(value[1:])
    out.append("")
    out.append("end LeanCodegen.LeanHeader")
    return "\n".join(out) + "\n"


def wrap(items, indent, close):
    lines, current = [], indent
    for index, item in enumerate(items):
        piece = item + ("," if index + 1 < len(items) else close)
        if len(current) + len(piece) + 1 > 100 and current.strip():
            lines.append(current.rstrip())
            current = indent
        current += piece + " "
    lines.append(current.rstrip())
    return lines


def rocq_file(f):
    v, lines = f["values"], f["lines"]
    hl = f["header_line"]
    out = ["(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)", "(** * Runtime constants of the pinned lean.h", "",
           "  This file is generated by %s from lean.h" % SCRIPT,
           "  (sha256 %s);" % f["digest"],
           "  do not edit it.  The values are those of lean.h compiled for x86-64",
           "  LP64 (see the script); [python3 %s --check] fails when" % SCRIPT,
           "  this file or LeanCodegen/Runtime/Header/Constants.lean differs from",
           "  what the script computes.  audit/compcert/LeanRuntimeContracts.v uses",
           "  these definitions. *)", "",
           "From Stdlib Require Import ZArith.", "Open Scope Z_scope.", ""]
    for macro, _kind, _lean, rocq, description in MACROS:
        text = "(** [%s] (lean.h:%d): %s. *)" % (
            macro, lines[macro], re.sub(r"`([^`]*)`", r"[\1]", description))
        out.extend(textwrap.wrap(text, 80, subsequent_indent="  ", break_long_words=False))
        out.append("Definition %s : Z := %d." % (rocq, v[macro]))
        out.append("")
    out.append("(** The byte offset of the header word holding [m_cs_sz], [m_other] and")
    out.append("  [m_tag] (lean.h:%d); [lean_object_m_rc_offset] is below. *)" % hl)
    out.append("Definition lean_header_word_offset : Z := %d."
               % (f["fields"]["m_cs_sz"][0] // 32 * 4))
    out.append("")
    for field, _lean, rocq in BITFIELDS:
        low, width = f["fields"][field]
        out.append("(** [%s]: its first bit in the header word, its width, and (for the" % field)
        out.append("  byte fields) its byte offset in the object (lean.h:%d). *)" % hl)
        out.append("Definition %s_bit : Z := %d." % (rocq, low - 32))
        out.append("Definition %s_width : Z := %d." % (rocq, width))
        if field != "m_cs_sz":
            out.append("Definition %s_offset : Z := %d." % (rocq, low // 8))
        out.append("")
    out.append("(** [sizeof] of the object structures (lean.h). *)")
    for name in SIZES:
        out.append("Definition %s_size : Z := %d." % (name, v["sizeof " + name]))
    out.append("")
    out.append("(** [offsetof] of their members (lean.h). *)")
    for name, member in MEMBERS:
        out.append("Definition %s_%s_offset : Z := %d."
                   % (name, member, v["offsetof %s.%s" % (name, member)]))
    return "\n".join(out) + "\n"


def check(lean_h=None, cc="cc", cflags=()):
    """0 if both generated files are current for `lean_h`, else 1 (with a message)."""
    f = facts(lean_h or default_lean_h(), cc, list(cflags))
    failures = 0
    for problem in emitc_disagreements(lean_h or default_lean_h(), f["values"]):
        print("DIFFERS  " + problem)
        failures += 1
    for path, text in ((LEAN_OUT, lean_file(f)), (ROCQ_OUT, rocq_file(f))):
        current = path.read_text() if path.exists() else None
        if current != text:
            print("DRIFT    %s is not what %s generates from %s (sha256 %s)"
                  % (path.relative_to(ROOT), SCRIPT, lean_h or default_lean_h(), f["digest"]))
            diff = difflib.unified_diff((current or "").splitlines(), text.splitlines(),
                                        "committed", "generated", n=0, lineterm="")
            for line in list(diff)[:20]:
                print("  " + line)
            failures += 1
        else:
            print("current  %s" % path.relative_to(ROOT))
    return 1 if failures else 0


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--lean-h", type=pathlib.Path, default=None)
    parser.add_argument("--cc", default=os.environ.get("CC", "cc"))
    parser.add_argument("--cflag", action="append", default=[],
                        help="an extra compiler flag (repeatable), e.g. -I for ccomp")
    parser.add_argument("--check", action="store_true")
    arguments = parser.parse_args()
    lean_h = arguments.lean_h or default_lean_h()
    if arguments.check:
        sys.exit(check(lean_h, arguments.cc, arguments.cflag))
    f = facts(lean_h, arguments.cc, arguments.cflag)
    problems = emitc_disagreements(lean_h, f["values"])
    if problems:
        sys.exit("header_constants: " + "\n".join(problems))
    LEAN_OUT.write_text(lean_file(f))
    ROCQ_OUT.write_text(rocq_file(f))
    print("wrote %s and %s from %s (sha256 %s)" % (LEAN_OUT.relative_to(ROOT),
                                                   ROCQ_OUT.relative_to(ROOT), lean_h,
                                                   f["digest"]))


if __name__ == "__main__":
    main()
