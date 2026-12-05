#!/usr/bin/env python3
# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Authors: Robert Joseph George
"""t4entry.py: regenerate and check the entry certificates of one recorded run of the t4 table
(t4q1's certificate sources).

usage: t4entry.py regen <run> <source tree> <lake build dir> <work dir> [--install <dir>]
       t4entry.py check <run> <dir>

measure/t4-entry.txt (one line per row: quarter, function, certificate sha256, its consumer, entry
form, entry certificate sha256, its consumer, manifest) is the table. <run> names one recorded
certify run by the directory of its manifests (`t4q1-entry`: the lines whose manifest path has
/t4q1-entry/); measure/t4.txt gives each row's point (the arguments of `--bridge`, column 4 of the
row line of the row's quarter) and, on the comment line that names the run's job, the sha256
prefix of the certify executable the run used (`certify sha256 <hex>`).

regen runs <lake build dir>/bin/certify, after checking that its sha256 starts with the recorded
prefix, with LEAN_PATH = <lake build dir>/lib/lean and the toolchain's library, from <source tree>
(the tree the run was made at), as ONE `certify --bridge <f> <point> ... --bridge-dir
<work>/bridge --emit-certificate <work>/published <module>` over the run's rows in the table's
order (the form of the run that measure/t4-entry.txt records); then compares the sha256 of every
published <tag>.lean with the line's certificate sha256 and of every <tag>.entry.lean with its entry
certificate sha256 (rows of entry form `none` have no entry certificate, and the run must publish
none). It prints one line per file (`match`, `DIFFERS <sha256>`, `MISSING`) and exits 1 unless every
file matches. With --install it then copies each entry certificate to
<dir>/LeanCodegenEntryCertificate/<tag>.lean (the module LeanCodegenEntryCertificate.<tag>, which
the set's release/BoxProbe.lean imports), only when every file matched.

check compares the sha256 of every <dir>/LeanCodegenEntryCertificate/<tag>.lean with the run's
entry certificate sha256 and fails on a missing, extra or different file (no certify run).
<tag> is the function with '.' as _2e_ (Bridge.tagOf).
"""
import hashlib, os, re, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
TABLE = os.path.join(HERE, 't4-entry.txt')
POINTS = os.path.join(HERE, 't4.txt')


def sha256(path):
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        for chunk in iter(lambda: f.read(1 << 20), b''):
            h.update(chunk)
    return h.hexdigest()


def tag_of(name):
    return name.replace('.', '_2e_')


def rows_of(run):
    rows = []
    with open(TABLE) as f:
        for line in f:
            if line.startswith('#') or not line.strip():
                continue
            cols = line.rstrip('\n').split('\t')
            if len(cols) != 8:
                raise SystemExit('t4entry: bad table line: ' + line[:200])
            if '/%s/' % run in cols[7]:
                rows.append({'quarter': cols[0], 'function': cols[1], 'certificate': cols[2],
                             'form': cols[4], 'entry': cols[5]})
    if not rows:
        raise SystemExit('t4entry: no line of %s names the run %s' % (TABLE, run))
    seen = set()
    for r in rows:
        if r['function'] in seen:
            raise SystemExit('t4entry: run %s has two lines for %s' % (run, r['function']))
        seen.add(r['function'])
    return rows


def points_and_sha(run, rows):
    points, sha = {}, None
    quarters = {r['quarter'] for r in rows}
    with open(POINTS) as f:
        for line in f:
            if line.startswith('#'):
                if run in line:
                    m = re.search(r'certify sha256 ([0-9a-f]+)', line)
                    if m:
                        if sha is not None and sha != m.group(1):
                            raise SystemExit('t4entry: two certify sha256 for %s in %s' % (run, POINTS))
                        sha = m.group(1)
                continue
            cols = line.rstrip('\n').split('\t')
            if len(cols) >= 4 and cols[0] in quarters:
                points[(cols[0], cols[2])] = cols[3]
    if sha is None:
        raise SystemExit('t4entry: no comment line of %s names the certify sha256 of %s' % (POINTS, run))
    out = []
    for r in rows:
        short = r['function'].rsplit('.', 1)[1]
        p = points.get((r['quarter'], short))
        if p is None:
            raise SystemExit('t4entry: no point for %s %s in %s' % (r['quarter'], short, POINTS))
        out.append(p)
    return out, sha


def regen(run, src, build, work, install):
    rows = rows_of(run)
    points, sha = points_and_sha(run, rows)
    certify = os.path.join(build, 'bin', 'certify')
    have = sha256(certify)
    print('t4entry: run %s, %d rows, certify %s sha256 %s (recorded prefix %s)' % (run, len(rows), certify, have, sha))
    if not have.startswith(sha):
        print('t4entry: FAILED: the certify executable is not the run\'s')
        return 1
    modules = {r['function'].rsplit('.', 1)[0] for r in rows}
    if len(modules) != 1:
        print('t4entry: FAILED: the rows are in %d modules' % len(modules))
        return 1
    module = modules.pop()
    prefix = subprocess.run(['lean', '--print-prefix'], capture_output=True, text=True, check=True).stdout.strip()
    env = dict(os.environ)
    env['LEAN_PATH'] = os.path.join(os.path.abspath(build), 'lib', 'lean') + ':' + os.path.join(prefix, 'lib', 'lean')
    published = os.path.join(work, 'published')
    if os.path.exists(published) and os.listdir(published):
        print('t4entry: FAILED: %s is not empty' % published)
        return 1
    flags = []
    for r, p in zip(rows, points):
        flags += ['--bridge', r['function'], p]
    cmd = [os.path.abspath(certify)] + flags + ['--bridge-dir', os.path.join(work, 'bridge'),
                                                '--emit-certificate', published, module]
    print('t4entry: cwd %s; LEAN_PATH %s' % (src, env['LEAN_PATH']))
    print('t4entry: ' + ' '.join(cmd))
    sys.stdout.flush()
    with open(os.path.join(work, 'certify.log'), 'w') as log:
        rc = subprocess.run(cmd, cwd=src, env=env, stdout=log, stderr=subprocess.STDOUT).returncode
    print('t4entry: certify exit %d (log %s)' % (rc, os.path.join(work, 'certify.log')))
    bad = 0 if rc == 0 else 1
    for r in rows:
        tag = tag_of(r['function'])
        files = [('certificate', tag + '.lean', r['certificate'])]
        if r['form'] != 'none':
            files.append(('entry', tag + '.entry.lean', r['entry']))
        elif os.path.exists(os.path.join(published, tag + '.entry.lean')):
            print('%s %s entry: UNEXPECTED (the table records none)' % (r['quarter'], r['function']))
            bad += 1
        for kind, name, want in files:
            path = os.path.join(published, name)
            if not os.path.exists(path):
                print('%s %s %s: MISSING %s' % (r['quarter'], r['function'], kind, name))
                bad += 1
                continue
            got = sha256(path)
            if got == want:
                print('%s %s %s: match %s' % (r['quarter'], r['function'], kind, got))
            else:
                print('%s %s %s: DIFFERS %s (recorded %s)' % (r['quarter'], r['function'], kind, got, want))
                bad += 1
    total = sum(2 if r['form'] != 'none' else 1 for r in rows)
    print('t4entry: %d of %d files match' % (total - (bad if rc == 0 else bad - 1), total))
    if bad:
        print('t4entry: FAILED')
        return 1
    if install:
        d = os.path.join(install, 'LeanCodegenEntryCertificate')
        os.makedirs(d, exist_ok=True)
        for r in rows:
            if r['form'] == 'none':
                continue
            tag = tag_of(r['function'])
            with open(os.path.join(published, tag + '.entry.lean'), 'rb') as f:
                data = f.read()
            with open(os.path.join(d, tag + '.lean'), 'wb') as f:
                f.write(data)
        print('t4entry: installed %d entry certificates in %s' % (sum(r['form'] != 'none' for r in rows), d))
    print('t4entry: ok')
    return 0


def check(run, directory):
    rows = rows_of(run)
    d = os.path.join(directory, 'LeanCodegenEntryCertificate')
    want = {tag_of(r['function']) + '.lean': r['entry'] for r in rows if r['form'] != 'none'}
    have = set(os.listdir(d)) if os.path.isdir(d) else set()
    bad = 0
    for name in sorted(want):
        path = os.path.join(d, name)
        if name not in have:
            print('%s: MISSING' % name)
            bad += 1
        elif sha256(path) != want[name]:
            print('%s: DIFFERS %s (recorded %s)' % (name, sha256(path), want[name]))
            bad += 1
        else:
            print('%s: match %s' % (name, want[name]))
    for name in sorted(have - set(want)):
        print('%s: EXTRA (no line of run %s)' % (name, run))
        bad += 1
    print('t4entry check %s: %d of %d entry certificates match, %d extra' %
          (run, len(want) - sum(1 for n in want if n not in have or sha256(os.path.join(d, n)) != want[n]),
           len(want), len(have - set(want))))
    if bad:
        print('t4entry check: FAILED')
        return 1
    print('t4entry check: ok')
    return 0


def main(argv):
    if len(argv) >= 6 and argv[1] == 'regen':
        install = None
        rest = argv[6:]
        if rest[:1] == ['--install'] and len(rest) == 2:
            install = rest[1]
        elif rest:
            raise SystemExit(__doc__)
        return regen(argv[2], argv[3], argv[4], argv[5], install)
    if len(argv) == 4 and argv[1] == 'check':
        return check(argv[2], argv[3])
    raise SystemExit(__doc__)


if __name__ == '__main__':
    sys.exit(main(sys.argv))
