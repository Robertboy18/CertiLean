#!/usr/bin/env python3
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
"""Check the block order of compose/run.sh.

Every .v file that run.sh compiles may `Require` only modules that are not compiled by run.sh
(CompCert, the standard library, the lean-import plugin) or files that an earlier `rocq compile`
of run.sh has compiled. A file compiled before a file it requires stops the compose only when
its compile is reached; this check reports that order in a second.

run.sh's blocks are in scripts it sources (`. audit/...sh` lines); the
check reads each sourced script in place of its line (with_sourced), so their compiled files keep
their place in the order.  The line `. "$root/audit/...sh"` (a trailing comment
allowed) is a sourced script too.

Usage: order.py [RUN_SH]   (default: the run.sh next to this file; the .v files are those of the tree of RUN_SH;
                            exit 1 on an order problem)
       order.py --test     (a run.sh with the two blocks swapped is refused, the right order passes; the
                            same for a block sourced in either form)
"""
import glob, os, re, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))


def compiled_order(text):
    """The files run.sh compiles, in order: direct `rocq compile X.v` lines and the words of the
    `for` loop around a `rocq compile "$f.v"` line (a `$name` list is read from its assignment)."""
    lines = text.split('\n')
    assigned = {m.group(1): m.group(2).split()
                for m in re.finditer(r'^(\w+)="([^"$]*)"', text, re.M)}
    order = []
    for i, line in enumerate(lines):
        code = line.split('#')[0]
        m = re.search(r'rocq compile[^>]*?\s"?([A-Za-z0-9_${}]+)\.v"?\s*\)?\s*>', code)
        if not m:
            continue
        name = m.group(1)
        if '$' not in name:
            order.append(name)
            continue
        for j in range(i, max(i - 60, -1), -1):
            loop = re.match(r'\s*for\s+\w+\s+in\s+(.*?)(;\s*do)?\s*$', lines[j].split('#')[0])
            if loop:
                words = []
                for w in loop.group(1).split():
                    words += assigned.get(w[1:], []) if w.startswith('$') else [w]
                # generated PA_/LOC_ files of theorem keys (FILE:name) require only compiled files
                order += [w for w in words if re.fullmatch(r'[A-Za-z0-9_]+', w)]
                break
    return order


def with_sourced(text, root, depth=0):
    """run.sh's text with each line `. PATH` or `. "$root/PATH"` (a script it sources, PATH relative
    to the root, a trailing comment allowed) replaced by that script's text, recursively; a sourced
    script that does not exist is an error."""
    out = []
    for line in text.split('\n'):
        m = re.fullmatch(r'\.\s+(?:(audit/\S+\.sh)|"\$root/(audit/[^"\s]+\.sh)")(?:\s+#.*)?\s*', line)
        if m and depth < 4:
            rel = m.group(1) or m.group(2)
            path = os.path.join(root, rel)
            if not os.path.isfile(path):
                raise SystemExit(f'compose order: run.sh sources {rel}, which does not exist')
            out.append(with_sourced(open(path).read(), root, depth + 1))
        else:
            out.append(line)
    return '\n'.join(out)


def problems(text, sources):
    order = compiled_order(text)
    known, done, out = set(order), set(), []
    for name in order:
        path = sources.get(name)
        if path:
            body = re.sub(r'\(\*.*?\*\)', '', open(path).read(), flags=re.S)
            for req in re.findall(r'Require\s+(?:Import\s+|Export\s+)?([A-Za-z0-9_. ]+)\.\s', body):
                for mod in req.split():
                    base = mod.split('.')[-1]
                    if base in known and base not in done and base != name:
                        out.append(f'{name}.v requires {base}, which run.sh compiles later')
        done.add(name)
    return order, out


def sources_of(root):
    return {os.path.basename(p)[:-2]: p for p in glob.glob(f'{root}/audit/**/*.v', recursive=True)}


def test():
    with tempfile.TemporaryDirectory() as d:
        os.makedirs(f'{d}/audit/x')
        open(f'{d}/audit/x/SemK.v', 'w').write('Require Import Coqlib.\n')
        open(f'{d}/audit/x/SetterK.v', 'w').write('Require Import Coqlib SemK.\n')
        good = 'rocq compile $i SemK.v > log/SemK.log\nrocq compile $i SetterK.v > log/SetterK.log\n'
        bad = 'rocq compile $i SetterK.v > log/SetterK.log\nrocq compile $i SemK.v > log/SemK.log\n'
        loop = 'files="SetterK SemK"\nfor f in $files; do\n  rocq compile $i "$f.v" > "log/$f.log"\ndone\n'
        src = sources_of(d)
        assert problems(good, src)[1] == []
        assert problems(bad, src)[1] == ['SetterK.v requires SemK, which run.sh compiles later']
        assert problems(loop, src)[1] == ['SetterK.v requires SemK, which run.sh compiles later']
        # a block in a sourced script keeps its place: sourced before the line that compiles what it
        # requires is refused, after it passes
        open(f'{d}/audit/x/blk.sh', 'w').write('rocq compile $i SetterK.v > log/SetterK.log\n')
        sbad = with_sourced('. audit/x/blk.sh\nrocq compile $i SemK.v > log/SemK.log\n', d)
        sgood = with_sourced('rocq compile $i SemK.v > log/SemK.log\n. audit/x/blk.sh\n', d)
        assert problems(sbad, src)[1] == ['SetterK.v requires SemK, which run.sh compiles later']
        assert problems(sgood, src) == (['SemK', 'SetterK'], [])
        # the same with `. "$root/..."` and a trailing comment (kinds-at.sh's form)
        abad = with_sourced('. "$root/audit/x/blk.sh"  # blk\nrocq compile $i SemK.v > log/SemK.log\n', d)
        agood = with_sourced('rocq compile $i SemK.v > log/SemK.log\n. "$root/audit/x/blk.sh"\n', d)
        assert problems(abad, src)[1] == ['SetterK.v requires SemK, which run.sh compiles later']
        assert problems(agood, src) == (['SemK', 'SetterK'], [])
    print('order.py --test: ok (7 cases)')


if __name__ == '__main__':
    if sys.argv[1:] == ['--test']:
        test()
        sys.exit(0)
    runsh = sys.argv[1] if len(sys.argv) > 1 else os.path.join(HERE, 'run.sh')
    root = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(runsh)), '..', '..', '..'))
    order, out = problems(with_sourced(open(runsh).read(), root), sources_of(root))
    for p in out:
        print(f'compose order: {p}')
    print(f'compose order: {len(order)} compiled files, {len(out)} order problems')
    sys.exit(1 if out else 0)
