#!/usr/bin/env python3
"""Dropped-step gate: the errors that certify goes on without.

    python3 -I scripts/dropped.py [--accepted FILE] [--list] REPORT.json...
    python3 -I scripts/dropped.py --sources [--root DIR]

Certify has many ways to certify a function and many claims for it, so an error in one of them is mostly an ordinary
answer: this route does not take the function. It can also be a fault of certify, which then only costs a claim or gives
a weaker one, and no test fails. So the JSON report has every such error (the fields `dropped` and `notAdded` of a
function, docs/COVERAGE.md), and this script reads them.

With reports (a directory stands for every `*.json` below it) it fails for each error that no line of the accepted
list matches (default scripts/dropped-accepted.txt; one `pattern: reason` line for each kind of ordinary answer, `#`
starts a comment), and for each file without a report, which a run that was stopped leaves. The pattern is a regular
expression for the start of the error with its names and numbers replaced (`normal`). A line `steps @ pattern: reason` is
for the steps alone that the regular expression `steps` matches, and a line about a check that is `false` needs them: the
same answer at a step whose check always holds is a fault. `--list` prints for each line how often it matched at each step,
so two runs over the same functions can be compared. A fault
(`FAULT`: a type mismatch, a term of the wrong form or of an unknown one, an unknown constant, a metavariable) is never
accepted by a pattern that does not contain the words of the fault, also when another attempt gave the theorem in the
end. Every mismatch of the kernel is a fault. A check that it evaluates to `false` is an answer, and certify says so in
other words, after it has seen the evaluation end in `false` (`falseCheck?`, CertiLean/Base/Dropped.lean). In a rejection
only a fault counts, since the report shows the rest as the reason. An accepted line that matches nothing is listed and
does not fail: a run over a few modules does not see every answer.

With `--sources` it reads the Lean files of the library and of certify instead, without the proof tactics of the library
(`LIBRARY`), and fails for each handler of an exception that ignores the error, that only writes it to a trace, or that only
tests its kind (`if e.isInterrupt then throw e`), and for each `attempt?` without a handler: such an error reaches no
report. The same for an error that only the handler of a second attempt uses, which is lost when that attempt succeeds.
It also fails for each claim that is left out when too few heartbeats are left, which is no error at all (`noteStopped`
with the reason "not tried: ..." records it). A place that is right to do so has a comment `-- No record: WHY` in the
five lines before it, on its own line or in the handler. It does not see an error that a function returned as a value and
the caller drops (`Except.toOption`).

Exits with status 1 when something is listed as new. Standard library only."""
import argparse, json, os, re, sys
from collections import Counter, defaultdict

# What a fault of certify looks like, as opposed to an answer about the function.
FAULT = re.compile(r'type mismatch|application type|function expected|type expected|unknown (constant|identifier|free var|decl|'
                   r'universe)|metavariable|AppBuilder|mkApp|failed to (synthesize|infer|elaborate|unify)|'
                   r'has already been declared|internal (exception|error)|(?-i:PANIC at)|unreachable code|index out of|'
                   r'loose bound|free variable|invalid (projection|field|constant|\{)|\bunexpected\b|\bexpected\b|'
                   r'has another form', re.I)
# What certify writes for a check that the kernel evaluates to `false`, before the statement of the check.
DECIDED = re.compile(r'(the kernel evaluates a check to `false`): .*')


def one_line(text):
    return re.sub(r'\s+', ' ', text).strip()


def normal(text):
    """`text` on one line, without what differs between functions: names with a dot, numbers, and the statement
    of a check that is `false`."""
    text = re.sub(r'«[^«»]*»', 'x', one_line(text))  # such a part of a name can have spaces and brackets
    text = DECIDED.sub(r'\1', text)
    text = re.sub(r"[^\s(){}\[\],;:`]*[\w»]\.[«\w][^\s(){}\[\],;:`]*", 'NAME', text)
    return re.sub(r'\d[\d,.]*', '#', text)


def steps(function):
    """The errors of the report of one function, as pairs of the step and the reason, and whether only a fault counts."""
    for field in ('dropped', 'notAdded'):
        for step in function.get(field) or []:
            yield step['step'], step['reason'], False
    if function.get('reason'):
        yield 'rejection', function['reason'], True
    for step in function.get('lastPasses') or []:
        yield step['pass'], step['reason'], True


def fault(reason):
    """The words that make `reason` a fault, or nothing. A name with a dot is none of them."""
    found = FAULT.search(normal(reason))
    return found and found.group(0)


def accepted(path):
    """The lines of the accepted list `path`: the patterns of the step and of the error, compiled, and the text of the second.
    `NAME` in a pattern is any name, since `normal` leaves a name without a dot as it is."""
    with open(path, encoding='utf-8') as file:
        lines = file.readlines()
    out = []
    for n, line in enumerate(lines, 1):
        if not line.strip() or line.startswith('#'):
            continue
        pattern, sep, reason = line.rstrip('\n').rpartition(': ')
        if not sep or not reason.strip():
            sys.exit(f'{path}:{n}: an accepted answer is `pattern: reason` or `steps @ pattern: reason`')
        steps, at, pattern = pattern.rpartition(' @ ')
        if not at and 'a check to `false`' in pattern:
            sys.exit(f'{path}:{n}: a check that is `false` is an ordinary answer at some steps only: name them')
        name = r'[^\s(){}\[\],;:`]+'
        out.append((re.compile(steps or '.*'), re.compile(pattern.replace('NAME', name)), pattern))
    return out


def reports(paths, unread):
    """The functions of the reports `paths`. A file that is no JSON, which a run that was stopped leaves, goes into `unread`."""
    for path in paths:
        files = [path] if os.path.isfile(path) else sorted(
            os.path.join(folder, name) for folder, _, names in os.walk(path) for name in names if name.endswith('.json'))
        for name in files:
            try:
                with open(name, encoding='utf-8') as file:
                    report = json.load(file)
            except ValueError as error:
                unread.append(f'{name}: {error}')
                continue
            for function in report.get('functions') or [] if isinstance(report, dict) else []:
                yield function


def check_reports(paths, listed, show):
    """The number of kinds of errors in the reports `paths` that no accepted line matches, and of the files without a report."""
    patterns, kinds, functions, unread = accepted(listed), defaultdict(list), 0, []
    used = [Counter() for _ in patterns]
    for function in reports(paths, unread):
        functions += 1
        for step, reason, only_faults in steps(function):
            words = fault(reason)
            if words or not only_faults:
                kinds[normal(reason), words].append((function['name'], step))
    new = 0
    for (text, words), places in sorted(kinds.items(), key=lambda kind: (not kind[0][1], -len(kind[1]), kind[0][0])):
        takes = [n for n, (_, regex, pattern) in enumerate(patterns)
                 if regex.match(text) and (not words or words.lower() in pattern.lower())]
        left = []
        for name, step in places:
            line = next((n for n in takes if patterns[n][0].fullmatch(step)), None)
            if line is None:
                left.append((name, step))
            else:
                used[line][re.sub(r'^(callee)\..*\.(\w+)$', r'\1.NAME.\2', step)] += 1
        if left:
            name, step = left[0]
            print(f"{'FAULT' if words else 'NEW'}\t{len(left)}\t{text[:300]}\t{name}: {step}")
            new += 1
    if show:
        for (_, _, pattern), steps_ in zip(patterns, used):
            for step, count in sorted(steps_.items()):
                print(f'accepted\t{count}\t{pattern}\t{step}')
    for name in unread:
        print(f'NO REPORT\t{name}')
    for (_, _, pattern), found in zip(patterns, used):
        if not found:
            print(f'no error in these reports: {pattern}')
    print(f'{functions} functions, {len(kinds)} kinds of errors, {new} not accepted' +
          (f'; {len(unread)} files without a report' if unread else ''))
    return new + len(unread)


# The functions whose last argument handles an exception.
HANDLERS = re.compile(r"(?<![\w.'])(?:attemptOr|attempt\?|tryFresh|boundedOr|tryCatchThe|tryCatchRuntimeEx|tryCatch)(?![\w'?])")
CATCH = re.compile(r"(?<![\w.'])catch\s+(\w+)\s*=>")
FUNCTION = re.compile(r"fun\s+(\w+)\s*=>")
# The comment that says why a place needs no record.
NOTE = '-- No record: '
# The proof tactics of the library, which certify does not run.
LIBRARY = ('CertiLean/Base/LoweringCases.lean', 'CertiLean/CompCert/V318/Semantics/StepTactic.lean',
           'CertiLean/Simulation/Rows/Row.lean', 'CertiLean/Source/Sx.lean')
# A file without any of these words has neither a handler nor such a comparison with the limit of heartbeats.
WORDS = ('catch', 'Catch', 'attempt', 'tryFresh', 'boundedOr', 'maxHeartbeats')
# A comparison with the limit that ends the attempt in the same breath.
SKIPPED = re.compile(r"\bmaxHeartbeats\b[^\n]*(?:\n[^\n]*){0,3}?\bthen\s+(?:return|pure)\s+(?:none|false|\{\}|\(\)|#\[\])")


def blank(text):
    """`text` with its comments and strings blanked, at the same places. An interpolation keeps its terms."""
    out, i, depth, stack = list(text), 0, 0, []

    def clear(a, b):
        for k in range(a, b):
            if out[k] != '\n':
                out[k] = ' '
    while i < len(text):
        if text.startswith('/-', i):
            start, level = i, 0
            while i < len(text):
                if text.startswith('/-', i):
                    level, i = level + 1, i + 2
                elif text.startswith('-/', i):
                    level, i = level - 1, i + 2
                    if level == 0:
                        break
                else:
                    i += 1
            clear(start, i)
        elif text.startswith('--', i):
            end = text.find('\n', i)
            end = len(text) if end < 0 else end
            clear(i, end)
            i = end
        elif re.match(r"'(\\.[^']*|[^'\\])'", text[i:i + 12]) and not re.match(r"[\w'!?]", text[i - 1:i]):
            end = i + re.match(r"'(\\.[^']*|[^'\\])'", text[i:i + 12]).end()
            clear(i, end)
            i = end
        elif text[i] == '"' or (text[i] == '}' and stack and stack[-1] == depth):
            if text[i] == '}':
                stack.pop()
                interpolated = True
            else:
                interpolated = bool(re.search(r"(?:[sfm]!|\]\s*|throwError\s+|reject\s+|panic!\s+)$", text[max(0, i - 12):i]))
            start = i
            i += 1
            while i < len(text) and text[i] != '"' and not (interpolated and text[i] == '{'):
                i += 2 if text[i] == '\\' else 1
            if i < len(text) and text[i] == '{':
                stack.append(depth)
            i += 1
            clear(start, i)
        else:
            depth += (text[i] == '{') - (text[i] == '}')
            i += 1
    return ''.join(out)


def closing(text, start):
    """The position after the bracket that closes the one at `start`."""
    level = 0
    for i in range(start, len(text)):
        level += (text[i] in '([{⟨') - (text[i] in ')]}⟩')
        if level == 0:
            return i + 1
    return len(text)


def column(text, at):
    """The indentation of the line of `at`."""
    line = text[text.rfind('\n', 0, at) + 1:]
    return len(line) - len(line.lstrip(' '))


def block(text, start, at):
    """The text from `start` to the end of its block: a line that starts at the column of the line of `at` or before it,
    or the bracket that closes one from before `start`. When the text after `start` begins on the next line, the column
    of that line counts, since Lean lets the body of a last argument start before the line of its `fun`."""
    first = re.compile(r'\s*(do\s*)?\n\s*').match(text, start)
    indent = column(text, first.end()) - 1 if first else column(text, at)
    level = 0
    for i in range(first.end() if first else start, len(text)):
        level += (text[i] in '([{⟨') - (text[i] in ')]}⟩')
        if level < 0:
            return text[start:i]
        if text[i] == '\n' and level == 0:
            line = text[i + 1:text.find('\n', i + 1)]
            if line.strip() and len(line) - len(line.lstrip(' ')) <= indent:
                return text[start:i]
    return text[start:]


def handlers(text):
    """The handlers of exceptions in the blanked `text`: the position, the variable of the exception, the start and the
    end of the body. An `attempt?` without a handler counts as one that ignores the exception."""
    for found in CATCH.finditer(text):
        yield found.start(), found.group(1), found.end(), found.end() + len(block(text, found.end(), found.start()))
    for found in HANDLERS.finditer(text):
        i, indent, arguments = found.end(), column(text, found.start()), 0
        while i < len(text):
            space = re.compile(r'\s*').match(text, i)
            i = space.end()
            if '\n' in space.group(0) and column(text, i) <= indent and not text.startswith('(', i):
                break
            inner = re.compile(r'\(\s*').match(text, i)
            handler = FUNCTION.match(text, inner.end() if inner else i)
            if handler:
                start = handler.end()
                yield handler.start(), handler.group(1), start, \
                    closing(text, i) - 1 if inner else start + len(block(text, start, i))
                arguments = 2
                break
            if inner:
                arguments += not re.compile(r'\w+\s*:=').match(text, inner.end())
                i = closing(text, i)
                continue
            atom = re.compile(r"[\w.«»'?!`]+|\$|<\|").match(text, i)
            if not atom or atom.group(0) in ('then', 'else', 'do', 'with', 'fun', 'match', 'if', 'let', 'return'):
                break
            arguments += 1
            i = atom.end()
        # `(attempt? : T)` and `match attempt? with` are variables of that name.
        if found.group(0) == 'attempt?' and arguments == 1:
            yield found.start(), '_', found.end(), found.end()


def keeps(variable, body):
    """Whether the handler `body` uses the exception `variable` for more than a trace or a test of its kind. After
    `if e.isInterrupt then throw e` every other error is lost."""
    name = rf"(?<![\w.]){re.escape(variable)}"
    body = re.sub(r'trace\[[^\]]*\][^\n]*(\n\s*[^\n]*\\\s*$)*', '', body, flags=re.M)
    body = re.sub(rf'{name}\.is[A-Z]\w*', ' ', body)
    body = re.sub(rf"(\bthen|\bunless\b[^\n]*\bdo|\|)\s+throw\s+{name}(?![\w'])", ' ', body)
    return re.search(rf"{name}(?![\w'])", body) is not None


def unrecorded(text):
    """The lines of the Lean source `text`, without a comment, where a handler loses the exception, or where a claim is left
    out for the heartbeats left."""
    if not any(word in text for word in WORDS):
        return
    code, lines = blank(text), text.split('\n')
    places = [found.end() for found in SKIPPED.finditer(code)]
    found = list(handlers(code))
    for at, variable, start, end in found:
        body, comments = code[start:end], text[start:end]
        # What only the handler of a later attempt uses is lost when that attempt succeeds.
        for _, _, first, last in found:
            if start < first and last <= end:
                gap = re.sub(r'[^\n]', ' ', code[first:last])
                body, comments = (part[:first - start] + gap + part[last - start:] for part in (body, comments))
        if NOTE not in comments and (variable == '_' or not keeps(variable, body)):
            places.append(at)
    for at in sorted(places):
        line = code.count('\n', 0, at) + 1
        if not any(NOTE in above for above in lines[max(0, line - 6):line]):
            yield line, lines[line - 1].strip()


def check_sources(root):
    new = files = 0
    for top in ('CertiLean', 'CertiLeanCertify'):
        for folder, _, names in sorted(os.walk(os.path.join(root, top))):
            for name in sorted(names):
                path = os.path.join(folder, name)
                if name.endswith('.lean') and os.path.relpath(path, root) not in LIBRARY:
                    files += 1
                    with open(path, encoding='utf-8') as file:
                        for line, text in unrecorded(file.read()):
                            print(f'{os.path.relpath(path, root)}:{line}: {text}')
                            new += 1
    print(f'{files} files, {new} places without a record')
    return new


def main():
    here = os.path.dirname(os.path.abspath(__file__))
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('reports', nargs='*')
    parser.add_argument('--accepted', default=os.path.join(here, 'dropped-accepted.txt'))
    parser.add_argument('--list', action='store_true', help='print the accepted kinds too')
    parser.add_argument('--sources', action='store_true')
    parser.add_argument('--root', default=os.path.dirname(here))
    arguments = parser.parse_args()
    if arguments.sources == bool(arguments.reports):
        parser.error('give reports or --sources')
    new = check_sources(arguments.root) if arguments.sources else check_reports(
        arguments.reports, arguments.accepted, arguments.list)
    sys.exit(1 if new else 0)


if __name__ == '__main__':
    main()
