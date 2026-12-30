"""Compare the table of foreign calls with the C++ sources of Lean's runtime.

usage: sources.py ROWS RUNTIME

ROWS is the output of Rows.lean, RUNTIME the folder src/runtime of a checkout of Lean at the revision of the toolchain.

1. The C types: each function of the table must have a definition, and its parameters and its result are compared with
   those of the contract. On Linux x86-64 size_t is uint64_t. Some rows use inline functions of lean.h,
   which is read for the functions of the table alone.
2. The state: which global and thread-local variables of the runtime can each function reach? The script follows calls by
   name through all files, in the branches of the preprocessor for Linux x86-64. A name with several definitions counts
   with all of them. So a chain of calls in the output is a possible one, not one that a call of the row takes.
"""
import collections
import os
import re
import sys

OBJECT = {"obj_arg", "b_obj_arg", "lean_obj_arg", "b_lean_obj_arg", "obj_res", "lean_obj_res",
          "lean_object *", "lean_object*", "object *", "object*"}
SAME = {"size_t": "uint64_t", "usize": "uint64_t", "unsigned": "uint32_t", "uint8": "uint8_t",
        "uint16": "uint16_t", "uint32": "uint32_t", "uint64": "uint64_t"}
DEFINED = {"__linux__", "__x86_64__", "__GNUC__", "__clang__", "__GLIBC__", "__cplusplus",
           "LEAN_MULTI_THREAD", "LEAN_USE_GMP", "LEAN_MIMALLOC"}
# State that the patterns below do not find by its declaration.
NAMED = {"lean_g_tls": "thread-local", "global_ev": "global", "errno": "thread-local"}


def without_comments(text):
    """The text without comments and string contents, at the same offsets and lines."""
    text = re.sub(r"//[^\n]*", lambda m: " " * len(m[0]), text)
    text = re.sub(r"/\*.*?\*/", lambda m: re.sub(r"[^\n]", " ", m[0]), text, flags=re.S)
    return re.sub(r'"(\\.|[^"\\\n])*"', lambda m: '"' + " " * (len(m[0]) - 2) + '"', text)


def holds(condition):
    """The value of a condition of the preprocessor on Linux, None when it asks for more than `defined`."""
    text = re.sub(r"defined\s*\(?\s*(\w+)\s*\)?", lambda m: str(m[1] in DEFINED), condition)
    text = text.replace("&&", " and ").replace("||", " or ").replace("!", " not ")
    return eval(text) if re.fullmatch(r"(?:True|False|and|or|not|[()\s])+", text) else None


def on_linux(text):
    """The text without the branches that Linux does not take. A branch with an unknown condition stays."""
    lines, stack = [], []  # an entry: [this branch is taken, an earlier one was]
    for line in text.split("\n"):
        m = re.match(r"\s*#\s*(ifdef|ifndef|if|elif|else|endif)\b(.*)", line)
        if not m:
            lines.append(line if all(taken for taken, _ in stack) else "")
            continue
        lines.append("")
        word, rest = m[1], m[2].strip()
        if word in ("ifdef", "ifndef"):
            value = (rest.split()[0] in DEFINED) == (word == "ifdef")
            stack.append([value, value])
        elif word == "if":
            value = holds(rest)
            stack.append([value is not False, bool(value)])
        elif word == "elif":
            value, before = holds(rest), stack[-1][1]
            stack[-1] = [not before and value is not False, before or bool(value)]
        elif word == "else":
            stack[-1][0] = not stack[-1][1]
        else:
            stack.pop()
    return "\n".join(lines)


def closing(text, start, left, right):
    """The offset of the bracket that closes the one at `start`."""
    depth = 0
    for i in range(start, len(text)):
        depth += (text[i] == left) - (text[i] == right)
        if depth == 0:
            return i
    return len(text)


def ctype(text):
    text = " ".join(text.replace("const ", "").replace("LEAN_EXPORT", "").split())
    return "lean_object*" if text in OBJECT else SAME.get(text, text)


def parameter(text):
    text = " ".join(text.split())
    if text in ("", "void"):
        return None
    m = re.match(r"^(.*?[\s*])([A-Za-z_]\w*)$", text)
    return ctype(text if not m or text in OBJECT or ctype(text) != text else m[1])


def main(rows_file, runtime):
    rows = [line[3:].rstrip("\n").split("|") for line in open(rows_file) if line.startswith("// ")]
    table = {symbol: (name, result, params.split(",") if params else []) for symbol, name, result, params in rows}
    assert rows and len(table) == len(rows), "no row, or two rows with one symbol"
    bodies, state, types = collections.defaultdict(list), dict(NAMED), collections.defaultdict(list)
    header = os.path.join(runtime, os.pardir, "include", "lean", "lean.h")
    text = on_linux(without_comments(open(header, errors="replace").read()))
    for m in re.finditer(r"static\s+inline\s+([\w\s*]+?)\s*\b(\w+)\s*\(([^()]*)\)\s*\{", text):
        if m[2] in table:
            at = f"lean.h:{text.count(chr(10), 0, m.start()) + 1}"
            types[m[2]].append((ctype(m[1]), [p for p in map(parameter, m[3].split(",")) if p], at))
            bodies[m[2]].append((at, text[m.end() - 1:closing(text, m.end() - 1, "{", "}") + 1]))
    trees = (os.path.join(runtime, os.pardir, sub) for sub in ("runtime", "kernel", "library"))
    for folder, _, names in sorted(row for tree in trees for row in os.walk(tree)):
        for name in sorted(names):
            if not name.endswith((".cpp", ".h")):
                continue
            path = os.path.join(folder, name)
            text = on_linux(without_comments(open(path, errors="replace").read()))
            at = lambda offset: f"{os.path.relpath(path, runtime)}:{text.count(chr(10), 0, offset) + 1}"
            for m in re.finditer(r'extern\s+"C"\s+([\w\s*]+?)\s*\b(\w+)\s*\(([^()]*)\)\s*\{', text.replace('" "', '"C"')):
                if m[2] in table:
                    params = [p for p in map(parameter, m[3].split(",")) if p]
                    types[m[2]].append((ctype(m[1]), params, at(m.start())))
            for m in re.finditer(r"\bLEAN_THREAD_(?:EXTERN_)?(?:PTR|VALUE|GLOBAL_PTR)\s*\([^,()]+,\s*(\w+)", text):
                state[m[1]] = "thread-local"
            for m in re.finditer(r"^\s*(?:static\s+)?[\w:<>*&\s]+?\b(g_\w+)\s*(?:;|=)", text, re.M):
                state.setdefault(m[1], "global")
            for m in re.finditer(r"\b([A-Za-z_]\w*)\s*\(", text):
                if m[1] in ("if", "for", "while", "switch", "catch", "return", "sizeof"):
                    continue
                end = closing(text, m.end() - 1, "(", ")")
                rest = re.match(r"\)\s*(?:const|noexcept|override|\s)*(?::[^;{]*)?\{", text[end:end + 400])
                if rest:
                    start = end + rest.end() - 1
                    bodies[m[1]].append((at(m.start()), text[start:closing(text, start, "{", "}") + 1]))

    differ, missing = [], [symbol for symbol in table if not types[symbol]]
    for symbol, (name, result, params) in table.items():
        for found, given, at in types[symbol]:
            if found != result:
                differ.append((symbol, f"{name} ({symbol}, {at}): result {result} in the contract, {found} in the runtime"))
            if len(given) != len(params):
                differ.append((symbol, f"{name} ({symbol}, {at}): parameters {params} in the contract, {given} in the runtime"))
            differ += [(symbol, f"{name} ({symbol}, {at}): parameter {i} is {a} in the contract and {b} in the runtime")
                       for i, (a, b) in enumerate(zip(params, given), 1) if a != b and len(given) == len(params)]
    print(f"C types: {len(rows)} rows with {sum(len(p) for _, _, p in table.values())} parameters, "
          f"{len(missing)} without a definition, {len({s for s, _ in differ})} that differ")
    for line in missing + [line for _, line in differ]:
        print(" ", line)

    def reach(symbol):
        """The state that the function can reach, each with a chain of calls that leads to it."""
        caller, todo, found = {symbol: None}, [symbol], {}
        while todo:
            function = todo.pop(0)
            for at, body in bodies.get(function, []):
                for word in sorted(set(re.findall(r"\b[A-Za-z_]\w*\b", body))):
                    if word in state:
                        found.setdefault(word, (function, at))
                    if word in bodies and word not in caller and re.search(rf"\b{word}\b\s*(<[^<>;(){{}}]*>)?\s*\(", body):
                        caller[word] = function
                        todo.append(word)
        def chain(function):
            return chain(caller[function]) + [function] if function else []
        return {word: (chain(function), at) for word, (function, at) in found.items()}

    users = collections.defaultdict(list)
    for symbol, (name, _, _) in table.items():
        for word, (chain, at) in reach(symbol).items():
            users[word].append((name, chain, at))
    print(f"\nState: {len(users)} variables of the runtime that a row can reach")
    for word in sorted(users, key=lambda w: (len(users[w]), w)):
        print(f"{word} ({state[word]}), {len(users[word])} rows")
        for name, chain, at in users[word]:
            print(f"  {name}: {' > '.join(chain)} ({at})")


if __name__ == "__main__":
    if len(sys.argv) != 3:
        sys.exit(__doc__)
    main(*sys.argv[1:])
