#!/usr/bin/env python3
# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Authors: Robert Joseph George
"""C0 (audit/bridge/frontend/README.md, section C0): the wrapper of an emitted C file.

  wrap-main.py CCOMP FLAGS FILE.c [ENTRY] > FILEWrap.c
  wrap-main.py --check FILE.c WRAP.c [ENTRY]
  wrap-main.py --test CCOMP FLAGS FILE.c [ENTRY]
  wrap-main.py --include CCOMP FLAGS FILE.c [ENTRY] > FILEInc.c

The C0 wrappers that c4.sh and c5.sh check are the include forms (diff-asm.sh writes
build/frontend/c/{ToneOf,ExitSeven}Wrap.c with --include; wrap-run.sh checks that the include
form it compiles and runs is these bytes); build mode's edited copy is tested, not checked in.

The wrapper is FILE.c byte for byte except its main. When FILE.c defines main, its main is the
region from the one line `int main(int argc, char ** argv) {` through the first following line
`}`, and the wrapper has, in place of the region,

  int main(void) {
    int argc = 0;
    char ** argv = (char **)0;
  <the body lines of the region, its one `lean_run_main(&run_main, argc, argv)` replaced by
   `run_main(argc, argv)`>
  }

the C text of zeroParameterMain of LeanCodegen/EmitC/ZeroParameterMain.lean (fixedArguments, then
the emitted body under directRunMain). When FILE.c defines no main, ENTRY (one C expression on one
line) is required and the wrapper is FILE.c followed by `int main(void) {`, `  return (int) ENTRY;`
and `}`. No header and no comment are added.

Build mode fails (exit 1, the reasons on stderr, nothing on stdout) unless
- FILE.c's text has no `#define` or `#undef` of main, lean_run_main or run_main, every line that
  starts with `int main(` is `int main(int argc, char ** argv) {`, and there is at most one;
- with main: the region ends with a line `}` and a newline, its body has the bytes
  `lean_run_main(&run_main, argc, argv)` exactly once, and the line
  `lean_object* run_main(int argc, char ** argv) {` is in FILE.c once, before the region; no ENTRY;
- without main: ENTRY is given and FILE.c ends with a newline;
- preprocessed with `CCOMP -E FLAGS` (line markers, literals and comments dropped), a file with
  only `#include <lean/lean.h>` has no token main and no token run_main, and FILE.c has the token
  main once more than lean.h with main (in `int main(int argc, char ** argv) {`), none more
  without; the token lean_run_main once more with main (in the call
  `lean_run_main(&run_main, argc, argv)`), none more without; and, with main, the token run_main
  twice (in `lean_object* run_main(int argc, char ** argv) {` and in the call).

--check exits 0 only if WRAP.c is the wrapper that build mode's text part computes from FILE.c
(it runs no preprocessor) and, by a separate split (a regular expression and a byte search, where
the builder splits lines), FILE.c = P + M + S and WRAP.c = P + W + S, with M the emitted main
region (from the start of its first line through its closing `}` and newline) and W the wrapper
main text; for a file without main M and S are empty and W is the appended main. It prints
`wrap-main.py --check: FILE.c -> WRAP.c: only the main replaced (prefix N bytes, suffix K bytes)`,
or the first differing byte offset on stderr and exits 1.

--include writes the include form of the C0 decision: FILE.c is not copied
but included byte for byte, by its base name (FILEInc.c must sit beside it). Without main it is

  #include "FILE.c"
  int main(void) {
    return (int) ENTRY;
  }

and with main the emitted main is renamed by the preprocessor and called with argc 0 and argv null:

  #define main lean_c0_emitted_main
  #include "FILE.c"
  #undef main
  int main(void) {
    return lean_c0_emitted_main(0, (char **)0);
  }

It refuses FILE.c as build mode does, and when FILE.c has the token lean_c0_emitted_main. It
then preprocesses both with `CCOMP -E FLAGS` (line markers and blank lines dropped, each line
stripped) and checks that the include form's text is FILE.c's, with the token main renamed (outside
literals) when FILE.c has main, followed by the new main: so, without main, the include form is the
same C program as build mode's wrapper (the same check holds there). It prints
`wrap-main.py --include: FILE.c -> FILEInc.c: ...` on stderr.

--test builds the wrapper, writes it and its modified copies into a temporary directory, checks
that --check accepts the wrapper and refuses each modified copy, and that build mode refuses
modified copies of FILE.c; it prints one line per case and
`# wrap-main.py --test: N cases, F unexpected`, and exits 1 if F > 0.
"""
import os
import re
import subprocess
import sys
import tempfile

SIGNATURE = b"int main(int argc, char ** argv) {"
RUN_MAIN = b"lean_object* run_main(int argc, char ** argv) {"
CALL = b"lean_run_main(&run_main, argc, argv)"
DIRECT = b"run_main(argc, argv)"
HEAD = b"int main(void) {\n  int argc = 0;\n  char ** argv = (char **)0;\n"
DEFINES = re.compile(rb"^[ \t]*#[ \t]*(define|undef)[ \t]+(main|lean_run_main|run_main)\b", re.M)
MAIN_LINE = re.compile(rb"^int main\(int argc, char \*\* argv\) \{\n", re.M)


def entry_main(entry):
    return b"int main(void) {\n  return (int) " + entry + b";\n}\n"


def entry_problems(entry):
    problems = []
    if not entry.strip():
        problems.append("ENTRY is empty")
    if re.search(rb"[;{}#\"'\\\r\n]|/\*|//", entry):
        problems.append("ENTRY is not one C expression on one line (no ; { } # quotes backslash comment)")
    depth = 0
    for byte in entry:
        depth += {ord("("): 1, ord(")"): -1}.get(byte, 0)
        if depth < 0:
            break
    if depth != 0:
        problems.append("ENTRY's parentheses are not balanced")
    return problems


def lines_of(data):
    """The lines of data, each with its newline (the last one without, if data has none at its end)."""
    pieces = data.split(b"\n")
    lines = [piece + b"\n" for piece in pieces[:-1]]
    if pieces[-1]:
        lines.append(pieces[-1])
    return lines


def line_of(data, offset):
    return data.count(b"\n", 0, offset) + 1


def build(data, entry):
    """The text part of build mode on the bytes of FILE.c: (the wrapper's bytes, []) or (None, reasons)."""
    problems = []
    lines = lines_of(data)
    starts = [i for i, line in enumerate(lines) if line.startswith(b"int main(")]
    mains = [i for i, line in enumerate(lines) if line == SIGNATURE + b"\n"]
    for match in DEFINES.finditer(data):
        problems.append("line %d: #%s of %s" % (line_of(data, match.start()), match.group(1).decode(),
                                                match.group(2).decode()))
    if problems:
        problems = ["FILE.c defines or undefines main, lean_run_main or run_main: " + p for p in problems]
    if len(starts) != len(mains):
        problems.append("a line starts with `int main(` and is not `int main(int argc, char ** argv) {`")
    if len(mains) > 1:
        problems.append("%d lines are `int main(int argc, char ** argv) {`" % len(mains))
    if entry is not None:
        problems += entry_problems(entry)
    if problems:
        return None, problems
    if not mains:
        if entry is None:
            problems.append("FILE.c defines no main: give the ENTRY expression")
        if not data.endswith(b"\n"):
            problems.append("FILE.c does not end with a newline")
        if problems:
            return None, problems
        return data + entry_main(entry), []
    start = mains[0]
    if entry is not None:
        problems.append("FILE.c defines main: give no ENTRY")
    end = next((i for i in range(start + 1, len(lines)) if lines[i].rstrip(b"\n") == b"}"), None)
    body = b""
    if end is None:
        problems.append("main (line %d) has no closing line `}`" % (start + 1))
    elif lines[end] != b"}\n":
        problems.append("main's closing line `}` has no newline")
    else:
        body = b"".join(lines[start + 1:end])
        if body.count(CALL) != 1:
            problems.append("main's body has `lean_run_main(&run_main, argc, argv)` %d times" % body.count(CALL))
    runs = [i for i, line in enumerate(lines) if line == RUN_MAIN + b"\n"]
    if len(runs) != 1 or runs[0] > start:
        problems.append("FILE.c does not have the line `lean_object* run_main(int argc, char ** argv) {` "
                        "once, before main (%d times)" % len(runs))
    if problems:
        return None, problems
    return b"".join(lines[:start]) + HEAD + body.replace(CALL, DIRECT) + b"}\n" + b"".join(lines[end + 1:]), []


def parts(data, entry):
    """The separate split of --check: (P, M, W, S) with FILE.c = P + M + S, or a reason."""
    found = list(MAIN_LINE.finditer(data))
    if len(found) > 1:
        return "FILE.c has %d lines `int main(int argc, char ** argv) {`" % len(found)
    if not found:
        if entry is None:
            return "FILE.c defines no main: give the ENTRY expression"
        return data, b"", entry_main(entry), b""
    begin, opened = found[0].start(), found[0].end()
    close = data.find(b"\n}\n", opened - 1)
    if close < 0:
        return "FILE.c's main has no closing line `}`"
    body = data[opened:close + 1]
    at = body.find(CALL)
    if at < 0 or body.find(CALL, at + 1) >= 0:
        return "FILE.c's main does not have `lean_run_main(&run_main, argc, argv)` exactly once"
    wrapper_main = HEAD + body[:at] + DIRECT + body[at + len(CALL):] + b"}\n"
    return data[:begin], data[begin:close + 3], wrapper_main, data[close + 3:]


def preprocess(ccomp, flags, path):
    out = subprocess.run([ccomp, "-E"] + flags.split() + [path], capture_output=True, text=True,
                         errors="replace")
    if out.returncode != 0:
        return None, "%s -E %s failed: %s" % (ccomp, path, " ".join(out.stderr.split())[:300])
    # drop line markers, string and character literals and comments
    text = "\n".join(l for l in out.stdout.splitlines() if not l.startswith("#"))
    text = re.sub(r'"(\\.|[^"\\])*"', '""', text)
    text = re.sub(r"'(\\.|[^'\\])*'", "''", text)
    return text, None


def tokens(text, name):
    return [m.start() for m in re.finditer(r"\b%s\b" % name, text)]


def token_problems(ccomp, flags, path, has_main):
    with tempfile.TemporaryDirectory() as d:
        probe = os.path.join(d, "probe.c")
        with open(probe, "w") as f:
            f.write("#include <lean/lean.h>\n")
        header, failure = preprocess(ccomp, flags, probe)
    if failure:
        return [failure]
    source, failure = preprocess(ccomp, flags, path)
    if failure:
        return [failure]
    problems = []
    for name in ("main", "run_main"):
        if tokens(header, name):
            problems.append("lean.h has the token %s" % name)
    want = 1 if has_main else 0
    flat = " ".join(source.split())
    mains = len(tokens(source, "main")) - len(tokens(header, "main"))
    if mains != want:
        problems.append("FILE.c, preprocessed, has the token main %d times more than lean.h, not %d" % (mains, want))
    if has_main and SIGNATURE.decode() not in flat:
        problems.append("FILE.c, preprocessed, has no `int main(int argc, char ** argv) {`")
    runs = len(tokens(source, "lean_run_main")) - len(tokens(header, "lean_run_main"))
    if runs != want:
        problems.append("FILE.c, preprocessed, has the token lean_run_main %d times more than lean.h, not %d"
                        % (runs, want))
    if has_main and CALL.decode() not in flat:
        problems.append("FILE.c, preprocessed, has no call `lean_run_main(&run_main, argc, argv)`")
    if has_main:
        calls = len(tokens(source, "run_main"))
        if calls != 2 or RUN_MAIN.decode() not in flat:
            problems.append("FILE.c, preprocessed, has the token run_main %d times, not twice (its definition "
                            "`lean_object* run_main(int argc, char ** argv) {` and the call)" % calls)
    return problems


def build_mode(ccomp, flags, path, entry):
    with open(path, "rb") as f:
        data = f.read()
    wrapper, problems = build(data, entry)
    has_main = re.search(rb"^int main\(", data, re.M) is not None
    problems += token_problems(ccomp, flags, path, has_main)
    if problems:
        for p in problems:
            sys.stderr.write("wrap-main.py: %s: %s\n" % (path, p))
        return 1
    sys.stdout.buffer.write(wrapper)
    return 0


def show(byte):
    return repr(bytes([byte]))[1:]


def check_mode(path, wrap_path, entry):
    with open(path, "rb") as f:
        data = f.read()
    with open(wrap_path, "rb") as f:
        wrap = f.read()
    label = "wrap-main.py --check: %s -> %s" % (path, wrap_path)
    built, problems = build(data, entry)
    split = parts(data, entry)
    if isinstance(split, str) and split not in problems:
        problems.append(split)
    if problems:
        for p in problems:
            sys.stderr.write("%s: FILE.c refused: %s\n" % (label, p))
        return 1
    prefix, _, wrapper_main, suffix = split
    failures = []
    if wrap != built:
        failures.append(("the wrapper that build mode computes", built))
    middle_end = len(wrap) - len(suffix)
    if not (wrap[:len(prefix)] == prefix and middle_end >= len(prefix) and wrap[middle_end:] == suffix
            and wrap[len(prefix):middle_end] == wrapper_main):
        failures.append(("P + W + S", prefix + wrapper_main + suffix))
    if not failures:
        print("%s: only the main replaced (prefix %d bytes, suffix %d bytes)" % (label, len(prefix), len(suffix)))
        return 0
    for what, expected in failures:
        n = 0
        while n < len(wrap) and n < len(expected) and wrap[n] == expected[n]:
            n += 1
        part = ("in the prefix" if n < len(prefix) else
                "in the main" if n < len(prefix) + len(wrapper_main) else
                "in the suffix" if n < len(expected) else "after the end")
        if n < len(wrap) and n < len(expected):
            detail = "expected %s, found %s" % (show(expected[n]), show(wrap[n]))
        elif n == len(wrap):
            detail = "WRAP.c ends there, %d bytes short" % (len(expected) - n)
        else:
            detail = "WRAP.c has %d more bytes" % (len(wrap) - n)
        sys.stderr.write("%s: first difference from %s at byte %d (line %d of WRAP.c, %s): %s\n"
                         % (label, what, n, line_of(wrap, n), part, detail))
    return 1


def changed(data, offset):
    """data with the byte at offset changed: a digit d to d + 1 mod 10, a letter to the other case."""
    byte = data[offset]
    if 48 <= byte <= 57:
        new = 48 + (byte - 48 + 1) % 10
    elif 65 <= byte <= 90 or 97 <= byte <= 122:
        new = byte ^ 32
    else:
        new = ord("X")
    return data[:offset] + bytes([new]) + data[offset + 1:], "line %d, %s -> %s" % (
        line_of(data, offset), show(byte), show(new))


def pick(data, low, high, pattern=None, last=False):
    """The offset of group 1 of the first match of pattern in data[low:high], else of the first (or last)
    letter or digit there; None if there is none."""
    if pattern is not None:
        match = re.compile(pattern).search(data, low, high)
        if match:
            return match.start(1)
    found = [m.start() for m in re.finditer(rb"[A-Za-z0-9]", data[low:high])]
    if not found:
        return None
    return low + (found[-1] if last else found[0])


def test_mode(ccomp, flags, path, entry_text):
    entry = os.fsencode(entry_text) if entry_text is not None else None
    extra = [entry_text] if entry_text is not None else []
    with open(path, "rb") as f:
        data = f.read()
    script = os.path.abspath(__file__)
    name = os.path.basename(path)
    count = {"cases": 0, "unexpected": 0}
    print("# wrap-main.py --test %s%s" % (path, " (ENTRY %s)" % entry_text if entry_text is not None else ""))

    def me(args):
        return subprocess.run([sys.executable, script] + args, capture_output=True)

    def last_line(err):
        lines = err.decode(errors="replace").strip().splitlines()
        return lines[-1] if lines else ""

    def report(ok, text):
        count["cases"] += 1
        if not ok:
            count["unexpected"] += 1
        print("%s: %s" % ("ok" if ok else "UNEXPECTED", text))

    def na(case, text, why):
        print("n/a: (%s) %s: %s" % (case, text, why))

    def finish():
        print("# wrap-main.py --test: %d cases, %d unexpected" % (count["cases"], count["unexpected"]))
        return 1 if count["unexpected"] else 0

    with tempfile.TemporaryDirectory(prefix="wrap-main-test.") as tmp:
        built = me([ccomp, flags, path] + extra)
        if built.returncode != 0 or not built.stdout:
            report(False, "build mode refused %s: %s" % (name, last_line(built.stderr)))
            return finish()
        wrap = built.stdout
        split = parts(data, entry)
        if isinstance(split, str):
            report(False, "the split of --check refused %s: %s" % (name, split))
            return finish()
        prefix, region, wrapper_main, suffix = split
        has_main = bool(region)
        wrap_path = os.path.join(tmp, "Wrap.c")
        with open(wrap_path, "wb") as f:
            f.write(wrap)
        accepted = me(["--check", path, wrap_path] + extra)
        report(accepted.returncode == 0,
               "accepted the built wrapper: %s" % accepted.stdout.decode(errors="replace").strip()
               if accepted.returncode == 0 else "the built wrapper refused: %s" % last_line(accepted.stderr))

        def refused_check(case, text, variant):
            variant_path = os.path.join(tmp, "Wrap-%s.c" % case)
            with open(variant_path, "wb") as f:
                f.write(variant)
            r = me(["--check", path, variant_path] + extra)
            # both comparisons must refuse: the builder's wrapper and the separate split P + W + S
            ok = (r.returncode == 1 and not r.stdout
                  and b"first difference from the wrapper that build mode computes" in r.stderr
                  and b"first difference from P + W + S" in r.stderr)
            shown = last_line(r.stderr).split(variant_path + ": ", 1)[-1]
            report(ok, ("refused (%s) %s: %s" % (case, text, shown))
                   if ok else "(%s) %s: --check exit %d %s" % (case, text, r.returncode, shown))

        def refused_build(case, text, variant, args, reason):
            directory = os.path.join(tmp, case)
            os.mkdir(directory)
            variant_path = os.path.join(directory, name)
            with open(variant_path, "wb") as f:
                f.write(variant)
            r = me([ccomp, flags, variant_path] + args)
            ok = r.returncode == 1 and not r.stdout and reason.encode() in r.stderr
            reasons = [l for l in r.stderr.decode(errors="replace").splitlines() if reason in l]
            shown = reasons[0].split(": ", 2)[-1] if reasons else last_line(r.stderr)
            report(ok, ("refused (%s) build mode: %s: %s" % (case, text, shown))
                   if ok else "(%s) build mode: %s: exit %d, %s" % (case, text, r.returncode, shown))

        start, end = len(prefix), len(prefix) + len(wrapper_main)

        def refused_byte(case, text, low, high, pattern=None, last=False):
            at = pick(wrap, low, high, pattern, last)
            if at is None:
                na(case, text, "no letter or digit there")
                return
            variant, where = changed(wrap, at)
            refused_check(case, "%s (byte %d, %s)" % (text, at, where), variant)

        # (a) a byte of the prefix: a constant of an earlier function body, else the first letter or digit
        refused_byte("a", "one byte of the prefix changed", 0, start, rb"= (\d)")
        # (b) a byte of the suffix
        if suffix:
            refused_byte("b", "one byte of the suffix changed", end, len(wrap))
        else:
            na("b", "one byte of the suffix changed", "the suffix is empty")
        if has_main:
            # (c) the fixed arguments: int argc = 0; -> int argc = 1;
            refused_byte("c", "one byte of the wrapper main changed, int argc = 0; -> int argc = 1;",
                         start, end, rb"int argc = (0);")
            # (c2) a byte of the copied body: the digit of a return, else its last letter or digit
            refused_byte("c2", "one byte of the copied body changed", start + len(HEAD), end - 2,
                         rb"return (\d)", last=True)
            # (c3) the allowed change not made
            body = region[len(SIGNATURE) + 1:-2]
            refused_check("c3", "the wrapper main with lean_run_main(&run_main, argc, argv) left in its body",
                          prefix + HEAD + body + b"}\n" + suffix)
            # (d) the emitted main kept, the wrapper main after it
            refused_check("d", "the emitted main left in place and the wrapper main added after it",
                          prefix + region + wrapper_main + suffix)
        else:
            # (c) a byte of the entry call: its last letter or digit
            refused_byte("c", "one byte of the wrapper main (the ENTRY expression) changed", start, end, last=True)
            na("c2", "one byte of the copied body changed", "no emitted main")
            na("c3", "lean_run_main(&run_main, argc, argv) left in the wrapper main", "no emitted main")
            na("d", "the emitted main left in place and the wrapper main added after it", "no emitted main")
        extra_line = b"int lean_codegen_extra;\n"
        refused_check("e", "an extra line `int lean_codegen_extra;` appended at the end", wrap + extra_line)
        refused_check("e2", "an extra line `int lean_codegen_extra;` inserted before the wrapper main",
                      prefix + extra_line + wrapper_main + suffix)
        test_main = SIGNATURE + b"\n  return 0;\n}\n"
        if has_main:
            refused_build("f", "FILE.c with its main twice", prefix + region + region + suffix, [],
                          "2 lines are")
            refused_build("g", "FILE.c whose main calls run_main(argc, argv) directly",
                          prefix + region.replace(CALL, DIRECT) + suffix, [], "main's body has")
        else:
            refused_build("f", "FILE.c with two mains appended", data + test_main + test_main, [], "2 lines are")
            refused_build("g", "FILE.c with a main without lean_run_main(&run_main, argc, argv) appended",
                          data + test_main, [], "main's body has")
        include = data.find(b"#include <lean/lean.h>\n")
        cut = include + len(b"#include <lean/lean.h>\n") if include >= 0 else 0
        refused_build("h", "FILE.c with the line `#define main x` (line %d)" % line_of(data, cut),
                      data[:cut] + b"#define main x\n" + data[cut:], extra, "defines or undefines")
    return finish()


RENAMED = b"lean_c0_emitted_main"
LITERAL_OR_MAIN = re.compile(r'"(?:\\.|[^"\\\n])*"|\'(?:\\.|[^\'\\\n])*\'|\bmain\b')


def flat(text):
    return [line.strip() for line in text.splitlines() if line.strip() and not line.startswith("#")]


def include_mode(ccomp, flags, path, entry):
    with open(path, "rb") as f:
        data = f.read()
    _, problems = build(data, entry)
    has_main = re.search(rb"^int main\(", data, re.M) is not None
    problems += token_problems(ccomp, flags, path, has_main)
    if re.search(rb"\b" + RENAMED + rb"\b", data):
        problems.append("FILE.c has the token lean_c0_emitted_main")
    if problems:
        for p in problems:
            sys.stderr.write("wrap-main.py --include: %s: %s\n" % (path, p))
        return 1
    name = os.fsencode(os.path.basename(path))
    if has_main:
        tail = b"int main(void) {\n  return " + RENAMED + b"(0, (char **)0);\n}\n"
        inc = b"#define main " + RENAMED + b"\n#include \"" + name + b"\"\n#undef main\n" + tail
    else:
        tail = entry_main(entry)
        inc = b"#include \"" + name + b"\"\n" + tail
    with tempfile.TemporaryDirectory() as tmp:
        copy = os.path.join(tmp, os.path.basename(path))
        with open(copy, "wb") as f:
            f.write(data)
        inc_path = os.path.join(tmp, "include-form.c")
        with open(inc_path, "wb") as f:
            f.write(inc)
        outs = []
        for source in (copy, inc_path):
            out = subprocess.run([ccomp, "-E"] + flags.split() + [source], capture_output=True, text=True,
                                 errors="replace")
            if out.returncode != 0:
                sys.stderr.write("wrap-main.py --include: %s -E %s failed: %s\n" % (ccomp, source, out.stderr[:300]))
                return 1
            outs.append(out.stdout)
    emitted, included = outs
    if has_main:
        emitted = LITERAL_OR_MAIN.sub(lambda m: m.group(0) if m.group(0)[0] in "\"'" else RENAMED.decode(), emitted)
    expected = flat(emitted) + flat(tail.decode())
    got = flat(included)
    if got != expected:
        at = next((i for i, (a, b) in enumerate(zip(got, expected)) if a != b), min(len(got), len(expected)))
        sys.stderr.write("wrap-main.py --include: %s: the preprocessed include form differs from FILE.c's text%s "
                         "and the new main at line %d of %d (%r, expected %r)\n" % (
                             path, " with main renamed" if has_main else "", at + 1, len(got),
                             got[at] if at < len(got) else None, expected[at] if at < len(expected) else None))
        return 1
    sys.stdout.buffer.write(inc)
    sys.stderr.write("wrap-main.py --include: %s -> include form: preprocessed, %d lines: FILE.c's%s, then int main(void)%s\n" % (
        path, len(got), " with main renamed to lean_c0_emitted_main" if has_main else "",
        " calling it with argc 0 and argv null" if has_main else " returning (int) ENTRY (build mode's wrapper, the same text)"))
    return 0


def main():
    args = sys.argv[1:]
    if args[:1] == ["--include"] and len(args) in (4, 5):
        return include_mode(args[1], args[2], args[3], os.fsencode(args[4]) if len(args) == 5 else None)
    if args[:1] == ["--check"] and len(args) in (3, 4):
        return check_mode(args[1], args[2], os.fsencode(args[3]) if len(args) == 4 else None)
    if args[:1] == ["--test"] and len(args) in (4, 5):
        return test_mode(args[1], args[2], args[3], args[4] if len(args) == 5 else None)
    if len(args) in (3, 4) and not args[0].startswith("--"):
        return build_mode(args[0], args[1], args[2], os.fsencode(args[3]) if len(args) == 4 else None)
    sys.stderr.write(__doc__)
    return 2


if __name__ == "__main__":
    sys.exit(main())
