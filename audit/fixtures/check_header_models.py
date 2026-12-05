#!/usr/bin/env python3
# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Robert Joseph George
"""Compare the Clight bodies of the header theorems with clightgen's output for lean.h.

For every line `symbol <TAB> theorem <TAB> function` printed by `HeaderModels.lean` (the Clight1
function of a `Computes` theorem about the lean.h function `symbol`, rendered by
`RocqEncoding.renderFunction`), and every line `symbol <TAB> table function <TAB> function <TAB>
names` (a table body with no `Computes` theorem, over the naming that numbers its comma-separated
C names 1, 2, ...: `lean_uint8_to_nat`, `lean_uint16_to_nat`, `lean_uint32_to_nat`,
`lean_uint8_of_nat`, ..., `lean_usize_of_nat`, `lean_int8_of_nat`, ..., `lean_isize_of_nat`,
`lean_int8_of_int`, ..., `lean_isize_of_int`, `lean_scalar_to_int64` and `lean_uint8_of_nat_mk`,
..., `lean_usize_of_nat_mk`), the script

1. extracts the `static inline` definition of `symbol` from the toolchain's lean.h, writes the
   definitions with `static inline` removed, in the order of lean.h, after `#include <stdint.h>`,
   `#include <stddef.h>`, `#define assert(expr)` (the empty `assert` that lean.h defines under
   `NDEBUG`, lean.h:71-78, which `lean_scalar_to_int64` calls) and the declarations of lean.h that
   the table bodies name (`declarations`) into a slice in a temporary directory, and runs
   `clightgen -Icompcert-include` on it;
2. reads the definition `f_<symbol>` of the generated `.v` (Clight after `SimplLocals`);
3. applies `SimplLocals` to the Lean function: a parameter whose address is not taken and a
   scalar variable whose address is not taken live in temporaries, so `Evar x` becomes
   `Etempvar x` (`SimplLocals.simpl_expr`), an assignment `Sassign (Evar x ty) e` of such a
   parameter or variable becomes `Sset x (make_cast e ty)` (`simpl_stmt`; the bodies of
   `lean_uintN_log2` assign their parameter `a`), and the variables join the front of the
   temporaries (`add_lifted`; `store_params` stores only the parameters whose address is taken,
   and no body takes one);
4. drops `Sskip` on either side of a sequence in both functions, as CompCert's printers do
   (`export/ExportClight.ml`), renames the parameters and temporaries of both to x1, x2, ... in
   the order of their declarations, names the other identifiers of a table body (the function it
   calls and the structure of its result type) by their C names as clightgen does (`_` followed
   by the C name), and compares the return types, calling conventions, parameters, variables,
   temporaries and bodies.

It prints one line per function and exits with status 1 if a function differs, is missing from
lean.h or from the clightgen output, or cannot be read.

The comparison is structural equality of the two functions after steps 3 and 4: the return type,
the calling convention, the parameters, variables and temporaries with their types and in their
order, and the statement tree, every node with its type. So it compares the type of every
expression node (the integer size, signedness and attribute), the promotions and conversions as
the `Ecast` nodes and the operation types of `Ebinop` and `Eunop`, the constants modulo their
width, the temporaries (their number, order, types and every use), and the body structure (the
statement constructors and the nesting of the sequences, `Sskip` dropped). A loop is CompCert's
`Sloop s1 s2`; clightgen prints `Sloop (Ssequence (Sifthenelse e Sskip Sbreak) s) Sskip` as
`Swhile e s` (`export/ExportClight.ml`), which the script reads as that `Sloop`. It does not compare
the composite environment (a `Tstruct` is its tag and attribute) or the global definitions, and
it says nothing about the values a theorem relates the body to (that is the theorem's statement).

With `--self-test` it also applies each mutation of `MUTATIONS` (a type changed, an operation
type changed, a cast dropped, a constant changed, a temporary added, retyped or two of them
reordered, two statements of a sequence exchanged, the return type changed, the `break` of a
loop's condition made a `skip`, the two statements of a loop exchanged) to the first function
found equal to which the mutation applies, and exits with status 1 unless the comparison rejects
every mutated function. It then reads the lines `mutant <TAB> symbol <TAB> theorem <TAB> function`
of `HeaderModels.lean`, one for every theorem line: the function of the statement of `theorem`
with that function changed to `HeaderModels.mutant` of it (a `return` after the body), extracted
by the same `renderBody` as the theorem's own line, so the line the audit would read if the
theorem's function were changed. It exits with status 1 unless every theorem line has one
`mutant` line, whose function is the function of the theorem line followed by `return` (so the
theorem line's function is the function of the theorem's statement, `mutant` being injective), and
the comparison finds every mutated function different from clightgen's function for `symbol`
(the `lean_uintN_log2` lines are the lines of the header rows `UInt8.computes_log2`, …,
`USize.computes_log2`).

Before the comparison it runs `header_constants.py --check` for the same lean.h (the generated
runtime constants `LeanCodegen/Runtime/Header/Constants.lean` and
`audit/compcert/LeanHeaderConstants.v`), and it also exits with status 1 if that check reports
drift.

Usage, from the repository root:

    source "$COMPCERT_ENV"   # a script that puts clightgen 3.18 on PATH
    python3 audit/fixtures/check_header_models.py [--lean-output FILE] [--lean-h FILE] \
        [--self-test]

Without `--lean-output` the script runs `lake env lean audit/fixtures/HeaderModels.lean`.
"""

import argparse
import os
import pathlib
import re
import subprocess
import sys
import tempfile

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import header_constants  # noqa: E402

ROOT = pathlib.Path(__file__).resolve().parents[2]
FIXTURES = ROOT / "audit" / "fixtures"


class Unsupported(Exception):
    pass


# ---------------------------------------------------------------- lean.h

def default_lean_h():
    toolchain = (ROOT / "lean-toolchain").read_text().strip()
    name = toolchain.replace("/", "--").replace(":", "---")
    return pathlib.Path.home() / ".elan" / "toolchains" / name / "include" / "lean" / "lean.h"


def extract_definitions(text, symbols):
    """The `static inline` definitions of `symbols` in `text`, by name, with their line."""
    found = {}
    for symbol in symbols:
        pattern = re.compile(r"^static\s+inline\s+[^;{]*?\b" + re.escape(symbol) + r"\s*\(",
                             re.M)
        match = pattern.search(text)
        if match is None:
            continue
        start = match.start()
        brace = text.index("{", match.end())
        depth = 0
        position = brace
        while True:
            if text[position] == "{":
                depth += 1
            elif text[position] == "}":
                depth -= 1
                if depth == 0:
                    break
            position += 1
        definition = text[start:position + 1]
        line = text.count("\n", 0, start) + 1
        found[symbol] = (line, re.sub(r"^static\s+inline\s+", "", definition))
    return found


def declarations(text, names):
    """The declarations of lean.h that the table bodies with the C names `names` use, for the
    slice: the structure `lean_object`, the type `lean_obj_res` of their result and the types
    `b_lean_obj_arg` and `lean_obj_arg` of their parameter, the head of the `static inline`
    definition of each function among `names` (`lean_usize_to_nat`, `lean_is_scalar`,
    `lean_unbox`, `lean_dec`), without the
    attribute macro `LEAN_ALWAYS_INLINE`, and the `LEAN_EXPORT` prototype of each other function
    among `names` (`lean_uint8_of_big_nat`), without `LEAN_EXPORT`.

    lean.h's `lean_object` is an anonymous structure (`typedef struct { ... } lean_object;`),
    which clightgen would name with a fresh `__N`; the slice tags it `lean_object`, so that
    clightgen names it `_lean_object`, the C name of the table. A Clight structure type is its
    tag and its attribute, so the tag changes only that name. A called function is declared by
    its head without its body: the call is `Scall` of `Evar f (Tfunction ...)` at the type of the
    head, and the body of `lean_usize_to_nat` calls `lean_box` and `lean_big_usize_to_nat`,
    which the slice would then also need."""
    if not names:
        return []
    found = []
    structure = re.search(r"^typedef\s+struct\s*\{[^{}]*\}\s*lean_object\s*;", text, re.M)
    result = re.search(r"^typedef\s+lean_object\s*\*\s*lean_obj_res\s*;", text, re.M)
    argument = re.search(r"^typedef\s+lean_object\s*\*\s*b_lean_obj_arg\s*;", text, re.M)
    owned = re.search(r"^typedef\s+lean_object\s*\*\s*lean_obj_arg\s*;", text, re.M)
    if structure is None or result is None or argument is None or owned is None:
        raise Unsupported("no typedef of lean_object, lean_obj_res, b_lean_obj_arg or lean_obj_arg "
                          "in lean.h")
    found.append(re.sub(r"^typedef\s+struct\s*\{", "typedef struct lean_object {",
                        structure.group(0)))
    found.append(result.group(0))
    found.append(argument.group(0))
    found.append(owned.group(0))
    inline = extract_definitions(text, sorted(names))
    for _, definition in sorted(inline.items()):
        head = definition[1][:definition[1].index("{")].rstrip()
        found.append(re.sub(r"\bLEAN_ALWAYS_INLINE\s+", "", head) + ";")
    for name in sorted(set(names) - set(inline)):
        prototype = re.search(r"^LEAN_EXPORT\s+([^;{]*?\b" + re.escape(name) + r"\s*\([^;{]*\);)",
                              text, re.M)
        if prototype is not None:
            found.append(prototype.group(1))
    return found


def static_inline_names(text, prefixes):
    names = re.findall(r"^static\s+inline\s+[^;{(]*?\b(lean_\w+)\s*\(", text, re.M)
    return sorted({name for name in names if name.startswith(prefixes)})


# ---------------------------------------------------------------- terms

def tokenize(text):
    return re.findall(r"\(|\)|,|::|[^\s(),]+", text)


def parse_sexpr(tokens, index=0):
    """A RocqEncoding s-expression: an atom or a parenthesized list."""
    token = tokens[index]
    if token == "(":
        items = []
        index += 1
        while tokens[index] != ")":
            item, index = parse_sexpr(tokens, index)
            items.append(item)
        return items, index + 1
    return token, index + 1


def parse_coq(tokens):
    """A Coq term of clightgen's output: applications, pairs and `::` lists."""

    def term(index):
        head, index = application(index)
        if index < len(tokens) and tokens[index] == "::":
            tail, index = term(index + 1)
            if tail == "nil":
                tail = []
            if not isinstance(tail, list) or (tail and tail[0] == "app"):
                raise Unsupported("list tail")
            return [head] + tail if isinstance(tail, list) else None, index
        return head, index

    def application(index):
        items = []
        while index < len(tokens) and tokens[index] not in (")", ",", "::"):
            item, index = atom(index)
            items.append(item)
        if not items:
            raise Unsupported("empty application")
        if len(items) == 1:
            return items[0], index
        return ("app",) + tuple(items), index

    def atom(index):
        token = tokens[index]
        if token == "(":
            items = []
            index += 1
            while True:
                item, index = term(index)
                items.append(item)
                if tokens[index] == ",":
                    index += 1
                    continue
                if tokens[index] == ")":
                    index += 1
                    break
                raise Unsupported("unexpected token " + tokens[index])
            if len(items) == 1:
                return items[0], index
            return ("pair",) + tuple(items), index
        return token, index + 1

    value, index = term(0)
    if index != len(tokens):
        raise Unsupported("trailing tokens")
    return value


def sequence(first, second):
    if first == ("Sskip",):
        return second
    if second == ("Sskip",):
        return first
    return ("Ssequence", first, second)


# ------------------------------------------------- the Lean side (RocqEncoding)

LEAN_SIZES = {"LeanClight.intsize_i8": "I8", "LeanClight.intsize_i16": "I16",
              "LeanClight.intsize_i32": "I32", "LeanClight.intsize_ibool": "IBool"}
LEAN_SIGNS = {"LeanClight.signed": "Signed", "LeanClight.unsigned": "Unsigned"}
LEAN_FLOATS = {"LeanClight.floatsize_f32": "F32", "LeanClight.floatsize_f64": "F64"}
LEAN_UNARY = {"LeanClight.unary_not_bool": "Onotbool", "LeanClight.unary_not_int": "Onotint",
              "LeanClight.unary_neg": "Oneg", "LeanClight.unary_abs_float": "Oabsfloat"}
LEAN_BINARY = {"add": "Oadd", "sub": "Osub", "mul": "Omul", "div": "Odiv", "mod": "Omod",
               "and": "Oand", "or": "Oor", "xor": "Oxor", "shift_left": "Oshl",
               "shift_right": "Oshr", "equal": "Oeq", "not_equal": "One", "less": "Olt",
               "greater": "Ogt", "less_equal": "Ole", "greater_equal": "Oge"}


def lean_int(item):
    if isinstance(item, list) and len(item) == 1 and re.fullmatch(r"-?\d+%Z", item[0]):
        return int(item[0][:-2])
    raise Unsupported("integer " + repr(item))


def lean_term(item):
    if isinstance(item, str):
        atoms = {"LeanClight.positive_one": 1, "nil": [], "None": None,
                 "LeanClight.statement_skip": ("Sskip",), "LeanClight.ctype_void": ("Tvoid",),
                 "LeanClight.statement_break": ("Sbreak",),
                 "LeanClight.statement_continue": ("Scontinue",)}
        if item in atoms:
            return atoms[item]
        raise Unsupported("atom " + item)
    head, args = item[0], item[1:]
    if head == "LeanClight.positive_bit0":
        return 2 * lean_term(args[0])
    if head == "LeanClight.positive_bit1":
        return 2 * lean_term(args[0]) + 1
    if head == "cons":
        return [lean_term(args[0])] + lean_term(args[1])
    if head == "pair":
        return (lean_term(args[0]), lean_term(args[1]))
    if head == "Some":
        return ("Some", lean_term(args[0]))
    if head == "LeanClight.make_attr":
        return "noattr" if args == ["false", "None"] else ("attr",) + tuple(map(str, args))
    if head == "LeanClight.make_calling_convention":
        return "cc_default" if args == ["None", "false", "false"] else ("cc",) + tuple(
            map(str, args))
    if head == "LeanClight.ctype_int":
        return ("Tint", LEAN_SIZES[args[0]], LEAN_SIGNS[args[1]], lean_term(args[2]))
    if head == "LeanClight.ctype_long":
        return ("Tlong", LEAN_SIGNS[args[0]], lean_term(args[1]))
    if head == "LeanClight.ctype_float":
        return ("Tfloat", LEAN_FLOATS[args[0]], lean_term(args[1]))
    if head == "LeanClight.ctype_pointer":
        return ("Tpointer", lean_term(args[0]), lean_term(args[1]))
    if head == "LeanClight.ctype_struct":
        return ("Tstruct", ("id", lean_term(args[0])), lean_term(args[1]))
    if head == "LeanClight.ctype_function":
        return ("Tfunction", lean_term(args[0]), lean_term(args[1]), lean_term(args[2]))
    constants = {"LeanClight.expr_const_int": ("Econst_int", 2 ** 32),
                 "LeanClight.expr_const_long": ("Econst_long", 2 ** 64),
                 "LeanClight.expr_const_float": ("Econst_float", 2 ** 64),
                 "LeanClight.expr_const_single": ("Econst_single", 2 ** 32)}
    if head in constants:
        name, modulus = constants[head]
        return (name, lean_int(args[0]) % modulus, lean_term(args[1]))
    if head == "LeanClight.expr_variable":
        return ("Evar", ("id", lean_term(args[0])), lean_term(args[1]))
    if head == "LeanClight.expr_temp_variable":
        return ("Etempvar", ("id", lean_term(args[0])), lean_term(args[1]))
    if head == "LeanClight.expr_unary":
        return ("Eunop", LEAN_UNARY[args[0]], lean_term(args[1]), lean_term(args[2]))
    if head == "LeanClight.expr_binary":
        operation = LEAN_BINARY[args[0].removeprefix("LeanClight.binary_")]
        return ("Ebinop", operation, lean_term(args[1]), lean_term(args[2]),
                lean_term(args[3]))
    if head == "LeanClight.expr_cast":
        return ("Ecast", lean_term(args[0]), lean_term(args[1]))
    if head == "LeanClight.expr_dereference":
        return ("Ederef", lean_term(args[0]), lean_term(args[1]))
    if head == "LeanClight.expr_address_of":
        return ("Eaddrof", lean_term(args[0]), lean_term(args[1]))
    if head == "LeanClight.expr_size_of":
        return ("Esizeof", lean_term(args[0]), lean_term(args[1]))
    if head == "LeanClight.expr_align_of":
        return ("Ealignof", lean_term(args[0]), lean_term(args[1]))
    if head == "LeanClight.statement_set_temp":
        return ("Sset", ("id", lean_term(args[0])), lean_term(args[1]))
    if head == "LeanClight.statement_call":
        result = lean_term(args[0])
        return ("Scall", None if result is None else ("Some", ("id", result[1])),
                lean_term(args[1]), lean_term(args[2]))
    if head == "LeanClight.statement_assign":
        return ("Sassign", lean_term(args[0]), lean_term(args[1]))
    if head == "LeanClight.statement_sequence":
        return sequence(lean_term(args[0]), lean_term(args[1]))
    if head == "LeanClight.statement_if_then_else":
        return ("Sifthenelse", lean_term(args[0]), lean_term(args[1]), lean_term(args[2]))
    if head == "LeanClight.statement_loop":
        return ("Sloop", lean_term(args[0]), lean_term(args[1]))
    if head == "LeanClight.statement_return":
        return ("Sreturn", lean_term(args[0]))
    if head == "LeanClight.make_function":
        returns, convention, params, variables, temps, body = map(lean_term, args)
        return {"return": returns, "callconv": convention,
                "params": [(("id", name), type_) for name, type_ in params],
                "vars": [(("id", name), type_) for name, type_ in variables],
                "temps": [(("id", name), type_) for name, type_ in temps], "body": body}
    raise Unsupported("Lean constructor " + head)


def addressed(term, found):
    if isinstance(term, tuple):
        if term and term[0] == "Eaddrof" and term[1][0] == "Evar":
            found.add(term[1][1])
        for part in term[1:]:
            addressed(part, found)
    elif isinstance(term, list):
        for part in term:
            addressed(part, found)
    return found


def make_cast(expression, type_):
    """CompCert's `SimplLocals.make_cast` on the LP64 target for integer types: `expression`
    itself where `classify_cast` from its type to `type_` is `cast_case_pointer` (`long` to
    `long`) or `cast_case_i2i I32` (an integer to a 32-bit integer), else
    `Ecast expression type_`."""
    source = expression[-1]
    if type_[0] == "Tint" and type_[1] != "IBool" and source[0] == "Tint":
        return expression if type_[1] == "I32" else ("Ecast", expression, type_)
    if type_[0] == "Tlong" and source[0] == "Tlong":
        return expression
    if type_[0] in ("Tint", "Tlong") and source[0] in ("Tint", "Tlong"):
        return ("Ecast", expression, type_)
    raise Unsupported("make_cast from %r to %r" % (source, type_))


def simpl_locals(function):
    """CompCert's SimplLocals on a function whose variables are integers whose address is not
    taken: a parameter whose address is not taken is a temporary (Clight2 binds the parameters
    to temporaries), so its uses become `Etempvar` and an assignment to it a `Sset` with
    `make_cast`, as for a lifted variable. A parameter whose address is taken stays in memory
    (`store_params` would store it at entry): its uses stay `Evar` and differ from clightgen's."""
    addresses = addressed(function["body"], set())
    lifted = {name for name, _ in function["params"]} - addresses
    variables = {name for name, _ in function["vars"]}
    if variables & addresses or any(
            type_[0] not in ("Tint", "Tlong") for _, type_ in function["vars"]):
        raise Unsupported("the Lean function has a variable that stays in memory")
    lifted |= variables

    def lift(term):
        if isinstance(term, tuple):
            if term and term[0] == "Evar" and term[1] in lifted:
                return ("Etempvar", term[1], term[2])
            if term and term[0] == "Sassign" and term[1][0] == "Evar" and term[1][1] in lifted:
                return ("Sset", term[1][1], make_cast(lift(term[2]), term[1][2]))
            return tuple(lift(part) if index else part for index, part in enumerate(term))
        if isinstance(term, list):
            return [lift(part) for part in term]
        return term

    return dict(function, vars=[], temps=function["vars"] + function["temps"],
                body=lift(function["body"]))


# ------------------------------------------------- the clightgen side (.v)

TYPE_ABBREVIATIONS = {
    "tvoid": ("Tvoid",), "tschar": ("Tint", "I8", "Signed", "noattr"),
    "tuchar": ("Tint", "I8", "Unsigned", "noattr"),
    "tshort": ("Tint", "I16", "Signed", "noattr"),
    "tushort": ("Tint", "I16", "Unsigned", "noattr"),
    "tint": ("Tint", "I32", "Signed", "noattr"), "tuint": ("Tint", "I32", "Unsigned", "noattr"),
    "tbool": ("Tint", "IBool", "Unsigned", "noattr"), "tlong": ("Tlong", "Signed", "noattr"),
    "tulong": ("Tlong", "Unsigned", "noattr"), "tfloat": ("Tfloat", "F32", "noattr"),
    "tdouble": ("Tfloat", "F64", "noattr")}


def coq_int(term, repr_name):
    if isinstance(term, tuple) and term[:2] == ("app", repr_name) and len(term) == 3:
        return int(term[2])
    raise Unsupported("integer " + repr(term))


def coq_term(term):
    if isinstance(term, str):
        if term in TYPE_ABBREVIATIONS:
            return TYPE_ABBREVIATIONS[term]
        if term == "nil":
            return []
        if term in ("None", "noattr", "cc_default"):
            return None if term == "None" else term
        if term in ("Sskip", "Sbreak", "Scontinue", "Tvoid"):
            return (term,)
        if term in ("I8", "I16", "I32", "IBool", "Signed", "Unsigned", "F32", "F64"):
            return term
        if re.fullmatch(r"_[\w']+", term):
            return ("id", term)
        if term in LEAN_UNARY.values() or term in LEAN_BINARY.values():
            return term
        raise Unsupported("atom " + term)
    if isinstance(term, list):
        return [coq_term(item) for item in term]
    if term[0] == "pair":
        return tuple(coq_term(item) for item in term[1:])
    head, args = term[1], term[2:]
    if head == "Tint":
        return ("Tint", args[0], args[1], coq_term(args[2]))
    if head == "Tlong":
        return ("Tlong", args[0], coq_term(args[1]))
    if head == "Tfloat":
        return ("Tfloat", args[0], coq_term(args[1]))
    if head == "tptr":
        return ("Tpointer", coq_term(args[0]), "noattr")
    if head == "Tpointer":
        return ("Tpointer", coq_term(args[0]), coq_term(args[1]))
    if head == "Tstruct":
        return ("Tstruct", coq_term(args[0]), coq_term(args[1]))
    if head == "Tfunction":
        return ("Tfunction", coq_term(args[0]), coq_term(args[1]), coq_term(args[2]))
    if head == "Econst_int":
        return ("Econst_int", coq_int(args[0], "Int.repr") % 2 ** 32, coq_term(args[1]))
    if head == "Econst_long":
        return ("Econst_long", coq_int(args[0], "Int64.repr") % 2 ** 64, coq_term(args[1]))
    if head == "Econst_float":
        inner = args[0]
        if not (isinstance(inner, tuple) and inner[:2] == ("app", "Float.of_bits")):
            raise Unsupported("float constant")
        return ("Econst_float", coq_int(inner[2], "Int64.repr") % 2 ** 64, coq_term(args[1]))
    if head == "Econst_single":
        inner = args[0]
        if not (isinstance(inner, tuple) and inner[:2] == ("app", "Float32.of_bits")):
            raise Unsupported("single constant")
        return ("Econst_single", coq_int(inner[2], "Int.repr") % 2 ** 32, coq_term(args[1]))
    if head == "Ssequence":
        return sequence(coq_term(args[0]), coq_term(args[1]))
    if head == "Swhile":
        return ("Sloop", sequence(("Sifthenelse", coq_term(args[0]), ("Sskip",), ("Sbreak",)),
                                  coq_term(args[1])), ("Sskip",))
    if head == "Sloop":
        return ("Sloop", coq_term(args[0]), coq_term(args[1]))
    if head == "Some":
        return ("Some", coq_term(args[0]))
    if head in ("Evar", "Etempvar", "Eunop", "Ebinop", "Ecast", "Ederef", "Eaddrof", "Esizeof",
                "Ealignof", "Sset", "Scall",
                "Sassign", "Sifthenelse", "Sreturn"):
        return (head,) + tuple(coq_term(arg) for arg in args)
    raise Unsupported("Clight constructor " + head)


def read_v(text):
    """The functions `f_<symbol>` of a clightgen `.v` file, by symbol, or the reason one cannot
    be read."""
    functions = {}
    for match in re.finditer(r"^Definition f_(\w+) := \{\|(.*?)\|\}\.", text, re.M | re.S):
        fields = {}
        try:
            for field in match.group(2).split(";"):
                if field.strip():
                    name, value = field.split(":=", 1)
                    fields[name.strip()] = coq_term(parse_coq(tokenize(value)))
        except (Unsupported, KeyError, IndexError, ValueError) as error:
            functions[match.group(1)] = Unsupported("clightgen output: %s" % error)
            continue
        functions[match.group(1)] = {
            "return": fields["fn_return"], "callconv": fields["fn_callconv"],
            "params": fields["fn_params"], "vars": fields["fn_vars"],
            "temps": fields["fn_temps"], "body": fields["fn_body"]}
    return functions


# ------------------------------------------------------------- comparison

def rename(function, c_names=()):
    """`function` with its parameters, variables and temporaries renamed to x1, x2, ... in the
    order of their declarations, and every other identifier `k` of a table body with the C names
    `c_names` named `_` followed by the `k`-th C name, as clightgen names it."""
    names = {}
    for name, _ in function["params"] + function["vars"] + function["temps"]:
        names.setdefault(name, ("id", "x%d" % (len(names) + 1)))
    for index, c_name in enumerate(c_names, 1):
        names.setdefault(("id", index), ("global", "_" + c_name))

    def walk(term):
        if isinstance(term, tuple):
            if len(term) == 2 and term[0] == "id":
                return names.get(term, ("global",) + term[1:])
            return tuple(walk(part) for part in term)
        if isinstance(term, list):
            return [walk(part) for part in term]
        return term

    return {key: walk(value) for key, value in function.items()}


def difference(lean, clight):
    for key in ("return", "callconv", "params", "vars", "temps", "body"):
        if lean[key] != clight[key]:
            return "%s: Lean %r, clightgen %r" % (key, lean[key], clight[key])
    return None


# ------------------------------------------------------------- self-test

def replace_first(term, change):
    """`term` with its first subterm (in preorder) at which `change` returns a term other than
    `None` replaced by that term, and whether one was."""
    changed = change(term)
    if changed is not None:
        return changed, True
    if isinstance(term, (tuple, list)):
        parts = list(term)
        for index, part in enumerate(parts):
            if isinstance(part, (tuple, list)):
                new, found = replace_first(part, change)
                if found:
                    parts[index] = new
                    return (tuple(parts) if isinstance(term, tuple) else parts), True
    return term, False


def flip_sign(type_):
    """`type_` at the other signedness, for an integer type, else `None`."""
    other = {"Signed": "Unsigned", "Unsigned": "Signed"}
    if isinstance(type_, tuple) and type_ and type_[0] == "Tint" and type_[1] != "IBool":
        return ("Tint", type_[1], other[type_[2]], type_[3])
    if isinstance(type_, tuple) and type_ and type_[0] == "Tlong":
        return ("Tlong", other[type_[1]], type_[2])
    return None


def in_body(change):
    def mutate(function):
        body, found = replace_first(function["body"], change)
        return dict(function, body=body) if found else None
    return mutate


def retyped(head):
    def change(term):
        if isinstance(term, tuple) and term and term[0] == head:
            type_ = flip_sign(term[-1])
            if type_ is not None:
                return term[:-1] + (type_,)
        return None
    return change


def drop_cast(term):
    if isinstance(term, tuple) and term and term[0] == "Ecast":
        return term[1]
    return None


def other_constant(term):
    if isinstance(term, tuple) and term and term[0] == "Econst_int":
        return ("Econst_int", (term[1] + 1) % 2 ** 32, term[2])
    return None


def exchange(term):
    if isinstance(term, tuple) and term and term[0] == "Ssequence":
        return ("Ssequence", term[2], term[1])
    return None


def loop_without_break(term):
    if isinstance(term, tuple) and term and term[0] == "Sloop":
        changed, found = replace_first(term[1], lambda part: ("Sskip",) if part == ("Sbreak",)
                                       else None)
        if found:
            return ("Sloop", changed, term[2])
    return None


def loop_exchanged(term):
    if isinstance(term, tuple) and term and term[0] == "Sloop" and term[1] != term[2]:
        return ("Sloop", term[2], term[1])
    return None


def extra_temporary(function):
    return dict(function, temps=function["temps"] + [
        (("id", "self_test_temporary"), ("Tint", "I32", "Signed", "noattr"))])


def retyped_temporary(function):
    for index, (name, type_) in enumerate(function["temps"]):
        other = flip_sign(type_)
        if other is not None:
            temps = list(function["temps"])
            temps[index] = (name, other)
            return dict(function, temps=temps)
    return None


def reordered_temporaries(function):
    temps = function["temps"]
    if len(temps) < 2 or temps[0][1] != temps[1][1]:
        return None
    return dict(function, temps=[temps[1], temps[0]] + temps[2:])


def other_return(function):
    other = flip_sign(function["return"])
    return None if other is None else dict(function, **{"return": other})


MUTATIONS = [
    ("the type of a temporary use", in_body(retyped("Etempvar"))),
    ("the operation type of a binary operation", in_body(retyped("Ebinop"))),
    ("the target type of a cast", in_body(retyped("Ecast"))),
    ("a cast dropped", in_body(drop_cast)),
    ("an int constant", in_body(other_constant)),
    ("two statements of a sequence exchanged", in_body(exchange)),
    ("the break of a loop made a skip", in_body(loop_without_break)),
    ("the two statements of a loop exchanged", in_body(loop_exchanged)),
    ("a temporary added", extra_temporary),
    ("the type of a temporary", retyped_temporary),
    ("two temporaries of the same type reordered", reordered_temporaries),
    ("the return type", other_return),
]


def self_test(compared):
    """Apply each mutation of `MUTATIONS` to the first function of `compared` (pairs of the Lean
    function after `simpl_locals`, the clightgen function, and the C names, found equal) to which
    it applies, and return the number of mutations the comparison accepts or that apply to no
    function."""
    failures = 0
    for description, mutate in MUTATIONS:
        for symbol, lean, clight, names in compared:
            mutated = mutate(lean)
            if mutated is not None and mutated != lean:
                if difference(rename(mutated, names), rename(clight)) is None:
                    failures += 1
                    print("ACCEPTS  %s at %s" % (description, symbol))
                else:
                    print("rejects  %s at %s" % (description, symbol))
                break
        else:
            failures += 1
            print("NO CASE  %s" % description)
    print("self-test: %d of %d mutations rejected" % (len(MUTATIONS) - failures, len(MUTATIONS)))
    return failures


def statement_self_test(models, mutants, clight):
    """For every theorem line `(symbol, theorem, function, "")` of `models`, check that its line
    in `mutants` (by symbol and theorem: the theorem's statement with its function changed to
    `HeaderModels.mutant` of it) is `function` followed by `return` (so `function` is the function
    of the theorem's statement), and compare that mutated function after `simpl_locals` with the
    clightgen function `clight[symbol]`. Return the number of theorem lines with no such line,
    whose line is not `function` followed by `return` or cannot be read, or whose mutated function
    the comparison accepts."""
    mutated = {}
    for symbol, theorem, rendered in mutants:
        mutated.setdefault((symbol, theorem), []).append(rendered)
    theorems = [(symbol, theorem, rendered) for symbol, theorem, rendered, names in models
                if not names]
    failures = 0
    for symbol, theorem, rendered in theorems:
        what = "the function of %s changed, at %s" % (theorem, symbol)
        lines = mutated.get((symbol, theorem), [])
        if len(lines) != 1:
            failures += 1
            print("NO CASE  %s (%d mutant lines)" % (what, len(lines)))
            continue
        try:
            function = lean_term(parse_sexpr(tokenize(rendered))[0])
            changed = lean_term(parse_sexpr(tokenize(lines[0]))[0])
            if changed != dict(function, body=sequence(function["body"], ("Sreturn", None))):
                raise Unsupported("the mutant line is not the function of the theorem line "
                                  "followed by `return`")
            if not isinstance(clight.get(symbol), dict):
                raise Unsupported("no clightgen function for " + symbol)
            accepted = difference(rename(simpl_locals(changed)), rename(clight[symbol])) is None
        except (Unsupported, KeyError, IndexError, ValueError) as error:
            failures += 1
            print("CANNOT   %s: %s" % (what, error))
            continue
        if accepted:
            failures += 1
            print("ACCEPTS  %s" % what)
        else:
            print("rejects  %s" % what)
    print("statement self-test: %d of %d theorems with their function changed rejected" % (
        len(theorems) - failures, len(theorems)))
    return failures


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--lean-output", type=pathlib.Path,
                        help="the output of `lake env lean audit/fixtures/HeaderModels.lean`")
    parser.add_argument("--lean-h", type=pathlib.Path, default=None)
    parser.add_argument("--clightgen", default="clightgen")
    parser.add_argument("--self-test", action="store_true",
                        help="also check that the comparison rejects each mutation of MUTATIONS "
                        "and the function of every theorem changed (the mutant lines)")
    arguments = parser.parse_args()

    constants_status = header_constants.check(arguments.lean_h)

    if arguments.lean_output:
        lean_output = arguments.lean_output.read_text()
    else:
        lean_output = subprocess.run(
            ["lake", "env", "lean", "audit/fixtures/HeaderModels.lean"], cwd=ROOT, check=True,
            capture_output=True, text=True).stdout
    models = re.findall(
        r"^(lean_\w+)\t(\S+)\t(\(LeanClight\.make_function [^\t]*\))(?:\t([\w,]+))?$",
        lean_output, re.M)
    if not models:
        print("no model in the Lean output")
        return 1
    mutants = re.findall(r"^mutant\t(lean_\w+)\t(\S+)\t(\(LeanClight\.make_function [^\t]*\))$",
                         lean_output, re.M)

    lean_h = arguments.lean_h or default_lean_h()
    header = lean_h.read_text()
    symbols = sorted({symbol for symbol, _, _, _ in models})
    definitions = extract_definitions(header, symbols)
    table_names = {name for *_, names in models for name in names.split(",") if names}
    try:
        prelude = declarations(header, table_names - set(symbols))
    except Unsupported as error:
        print("cannot write the slice: %s" % error)
        return 1

    with tempfile.TemporaryDirectory() as directory:
        slice_c = pathlib.Path(directory) / "header_models_slice.c"
        defined = sorted((symbol for symbol in symbols if symbol in definitions),
                         key=lambda symbol: definitions[symbol][0])
        slice_c.write_text(
            "#include <stdint.h>\n#include <stddef.h>\n#define assert(expr)\n\n" + "\n\n".join(
                prelude + [definitions[symbol][1] for symbol in defined]) + "\n")
        subprocess.run([arguments.clightgen, "-I" + str(FIXTURES / "compcert-include"),
                        str(slice_c)], cwd=directory, check=True)
        clight = read_v(slice_c.with_suffix(".v").read_text())

    failures = 0
    compared = []
    for symbol, theorem, rendered, names in models:
        try:
            if symbol not in definitions:
                raise Unsupported("no static inline definition in " + str(lean_h))
            if symbol not in clight:
                raise Unsupported("no definition f_%s in the clightgen output" % symbol)
            if isinstance(clight[symbol], Unsupported):
                raise clight[symbol]
            item, _ = parse_sexpr(tokenize(rendered))
            simplified = simpl_locals(lean_term(item))
            c_names = names.split(",") if names else ()
            reason = difference(rename(simplified, c_names), rename(clight[symbol]))
            if reason is None:
                compared.append((symbol, simplified, clight[symbol], c_names))
        except (Unsupported, KeyError, IndexError, ValueError) as error:
            reason = "cannot compare: %s" % error
        line = definitions.get(symbol, ("?",))[0]
        if reason is None:
            print("equal    %s (lean.h:%s) %s" % (symbol, line, theorem))
        else:
            failures += 1
            print("DIFFERS  %s (lean.h:%s) %s\n  %s" % (symbol, line, theorem, reason))

    prefixes = ("lean_uint8_", "lean_uint16_", "lean_uint32_", "lean_uint64_", "lean_usize_",
                "lean_int8_of_nat", "lean_int16_of_nat", "lean_int32_of_nat", "lean_int64_of_nat",
                "lean_isize_of_nat", "lean_int8_of_int", "lean_int16_of_int", "lean_int32_of_int",
                "lean_int64_of_int", "lean_isize_of_int", "lean_scalar_to_int64", "lean_bool_to_",
                "lean_float_", "lean_float32_")
    others = [name for name in static_inline_names(header, prefixes) if name not in symbols]
    print("%d of %d Clight bodies equal to clightgen's output for lean.h (%s)" % (
        len(models) - failures, len(models), lean_h))
    print("%d static inline functions of lean.h with these prefixes have no Computes theorem and "
          "no compared table body: %s" % (len(others), " ".join(others)))
    rejected = self_test(compared) if arguments.self_test else 0
    if arguments.self_test:
        rejected += statement_self_test(models, mutants, clight)
    return 1 if failures or constants_status or rejected else 0


if __name__ == "__main__":
    sys.exit(main())
