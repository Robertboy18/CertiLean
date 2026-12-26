"""Lean source outside comments: the occurrences of `native_decide` (and `decide +native`), and a file without its
comments."""

import re

IDENT = re.compile(r"[A-Za-z0-9_'!?.À-῿⁰-⯿　-￿]")


def code_mask(src):
    """A list of booleans: True where the character is code (not a comment, string or char literal)."""
    n = len(src)
    mask = [True] * n
    i = 0
    while i < n:
        c = src[i]
        if src.startswith("--", i):
            j = src.find("\n", i)
            j = n if j < 0 else j
            for k in range(i, j):
                mask[k] = False
            i = j
        elif src.startswith("/-", i):
            depth, j = 1, i + 2
            while j < n and depth:
                if src.startswith("/-", j):
                    depth, j = depth + 1, j + 2
                elif src.startswith("-/", j):
                    depth, j = depth - 1, j + 2
                else:
                    j += 1
            for k in range(i, j):
                mask[k] = False
            i = j
        elif c == '"' or (c == "r" and re.match(r'r#*"', src[i:i + 10]) and (i == 0 or not IDENT.match(src[i - 1]))):
            if c == "r":
                m = re.match(r'r(#*)"', src[i:])
                close = '"' + m.group(1)
                j = src.find(close, i + len(m.group(0)))
                j = n if j < 0 else j + len(close)
            else:
                j = i + 1
                while j < n and src[j] != '"':
                    j += 2 if src[j] == "\\" else 1
                j += 1
            for k in range(i, min(j, n)):
                mask[k] = False
            i = j
        elif c == "'" and (i == 0 or not IDENT.match(src[i - 1])):
            m = re.match(r"'(\\.[^']*|[^'\\])'", src[i:])
            if m:
                for k in range(i, i + len(m.group(0))):
                    mask[k] = False
                i += len(m.group(0))
            else:
                i += 1
        else:
            i += 1
    return mask


# A comment or the start of one, or what can contain the look of one: a raw string, a string, a character (no prime of an
# identifier) or a quoted identifier.
TOKEN = re.compile(r"""--[^\n]*|/-|(?<![\w'!?])r(\#*)"|"(?:\\.|[^"\\])*"|(?<![\w'!?])'(?:\\[^']+|[^'\\])'|«[^»]*»""", re.S)
BLOCK = re.compile(r"/-|-/")


def without_comments(src):
    """The lines of a file without comments, trailing blanks and empty lines. Two files with the same lines are the same
    code."""
    out, i = [], 0
    while m := TOKEN.search(src, i):
        out.append(src[i:m.start()])
        i = m.end()
        if m.group().startswith("--"):
            continue
        if m.group() == "/-":
            depth = 1
            while depth and (b := BLOCK.search(src, i)):
                depth, i = depth + (1 if b.group() == "/-" else -1), b.end()
            i = i if not depth else len(src)
            continue
        if m.group(1) is not None:  # a raw string ends at a quote with as many `#`
            end = src.find('"' + m.group(1), i)
            i = len(src) if end < 0 else end + 1 + len(m.group(1))
        out.append(src[m.start():i])
    out.append(src[i:])
    return [line for line in map(str.rstrip, "".join(out).split("\n")) if line]


PATTERN = re.compile(r"native_decide|decide\s*\+native\b|decide\s*\(\s*config\s*:=\s*\{\s*native\s*:=\s*true\s*\}\s*\)")


def occurrences(src):
    """The (start, end) offsets of the tactic uses, in order."""
    mask = code_mask(src)
    out = []
    for m in PATTERN.finditer(src):
        s, e = m.start(), m.end()
        if not mask[s]:
            continue
        if s > 0 and IDENT.match(src[s - 1]):
            continue
        if m.group(0) == "native_decide" and e < len(src) and IDENT.match(src[e]):
            continue
        out.append((s, e))
    return out
