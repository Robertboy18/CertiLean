#!/bin/sh
# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Authors: Robert Joseph George
#
# C0 (audit/bridge/frontend/README.md, section C0): the wrappers of wrap-main.py for
# the emitted C of ToneOf (entry toneOf((uint8_t) 1), as lean_codegen_entry of
# LeanCodegen/EndToEnd/ToneOf/Entry.lean, in an int main(void) appended to the emitted file;
# expected exit 20) and ExitSeven (its emitted main replaced by int main(void), argc 0, argv
# null, run_main called directly; expected exit 7), compiled with the stock ccomp under the pinned
# flags of diff-asm.sh, linked by leanc (with lean_is_scalar_compcert.c compiled by cc,
# and the object files
# of the repository modules that the emitted initializer imports, and their imports, which
# `lake build --no-build` must find up to date) and run:
#
#   audit/bridge/frontend/wrap-run.sh
#
# The emitted C and the adapted lean.h are those of diff-asm.sh (build/frontend/c,
# build/frontend/include).  The edited copy (build mode, a test of wrap-main.py; no theorem is
# about it): each generated wrapper must pass `wrap-main.py --check` (the emitted file and the
# wrapper are the same bytes except the main) and `wrap-main.py --test` must pass on each emitted
# file (--check accepts the wrapper and refuses modified ones, build mode refuses modified emitted
# files).  Then each module's include form (C0: the
# emitted X.c included byte for byte, main renamed with the preprocessor, int main(void) added),
# the C file that c4.sh and c5.sh check: `wrap-main.py --include` writes <X>Inc.c beside the
# copy of X.c and checks that, preprocessed, it is X.c's text (main renamed when X.c has main)
# followed by the new main (without main: build mode's wrapper, the same text); <X>Inc.c must be
# build/frontend/c/<X>Wrap.c byte for byte (diff-asm.sh's wrapper, which c4.sh exports and
# compares; the sha256 of both is printed); it is compiled, linked and run the same way.  The run
# lines below give the rows of audit/bridge/frontend/entries.txt (`c4.py entries` reads them:
# `run X N [ENTRY]`; diff-asm.sh writes the wrappers from them).  Writes build/frontend/wrap/<X>/
# and exits 1 unless every wrapper and include form is generated and passes its checks, every
# include form is diff-asm.sh's wrapper, and each compiles, links and exits with the expected code.
# After the run lines, the same `run <S> N [ENTRY]` at each line `<S> N
# <module> <function> <ENTRY>` of build/frontend/c/certify-runs.txt, the certify rows whose C file
# diff-asm.sh wrote with EmitRows.lean (ENTRY `-`: the emitted main); these are no run lines, so
# they are not rows of the generated table (they are rows of CERT's table).
# No link passes --allow-multiple-definition any more, so
# a symbol that two linked objects define fails the link (audit/bridge/frontend/tests/
# wrap-run-duplicate.sh checks it).  The one duplicate of the rows is resolved at its source, as
# one definition.  When the wrapped file is a toolchain module's own C file (certify rows 6-14, of
# Init.System.Uri, Init.System.FilePath and Std.Time.Zoned.Database.Basic), the wrapper object
# defines that module's initializers, and the module's member of leanc's archives (the member
# whose symbol table entry defines the wrapper's initialize_ symbol, such as libInit.a's
# FilePath.c.o.export) defines them too; the linker extracts that member when another member
# needs one of its other functions (row 12: libInit.a's IO.c.o.export calls System.FilePath.join;
# the members of the other rows are not needed).  The link takes, instead, a copy of the member in
# which exactly the global symbols that the wrapper object also defines are weak (objcopy
# --weaken-symbol), in an archive of its own ahead of leanc's archives, so the linker extracts the
# copy and never the member, and each of those symbols has one strong definition, the wrapper's
# (a common symbol of the wrapper, such as row 12's l_System_FilePath_extSeparator, wins over a
# weak one).  Each link writes its map (-Wl,-Map, kept as <exe>.map.gz) and lld's --why-extract
# list (<exe>.why), and fails unless the map shows every global symbol that the wrapper object
# defines (commons included) provided by that object and by no other, no symbol that the wrapper
# object uses provided by the copy, and the original member not extracted: this rejects what the
# linker does not report, such as a common symbol of the wrapper overridden by another object's
# definition.  The run then executes the wrapper's definitions, the ones compared and checked; a
# repository module's own object is never linked.
set -eu
root=$(cd "$(dirname "$0")/../../.." && pwd)
cd "$root"
out=build/frontend
ccomp=${CCOMP:-ccomp}
prefix=$(lean --print-prefix)
leanc="$prefix/bin/leanc"
include=$root/$out/include
fixtures=$root/audit/fixtures/compcert-include
flags="-fno-cse -fno-redundancy -DNDEBUG -DLEAN_COMPCERT -I $fixtures -I $include"
[ "${1-}" = --link ] || [ -f "$include/lean/lean.h" ] || { echo "no $include/lean/lean.h: run diff-asm.sh first"; exit 1; }

# The repository modules that the "// Imports:" line of a C file names, and their imports.
modules_of() {
  python3 - "$1" <<'PY'
import os, re, sys
def source(module):
    for directory in (".", "tests"):
        path = os.path.join(directory, module.replace(".", "/") + ".lean")
        if os.path.isfile(path):
            return path
    return None
def imports(module):
    found = []
    for line in open(source(module)):
        match = re.match(r"\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(\S+)", line)
        if match:
            found.append(match.group(1))
    return found
roots = []
for line in open(sys.argv[1]):
    if line.startswith("// Imports:"):
        roots += [w for w in line.split()[2:] if w not in ("public", "meta", "import", "all", "private")]
seen, todo = set(), roots
while todo:
    module = todo.pop()
    if module in seen or source(module) is None:
        continue
    seen.add(module)
    todo.extend(imports(module))
print(" ".join(sorted(seen)))
PY
}

# The one-definition link of a wrapper object (see above): `one_definition row OBJ EXE
# LEANC` writes the archive EXE.row.a, a copy of the toolchain's archive member of OBJ's module
# with the global symbols that OBJ also defines made weak, and prints its path (nothing when no
# archive of leanc's link line has a member that defines OBJ's initialize_ symbol); EXE.row.txt
# names the member and the weakened symbols.  `one_definition check OBJ EXE` reads the link's map
# EXE.map and lld's --why-extract list EXE.why, prints one line and exits 1 unless every global
# symbol that OBJ defines is provided by OBJ alone, no symbol that OBJ uses by the copy, and the
# original member is not extracted; it compresses the map to EXE.map.gz.
one_definition() {
  python3 - "$@" <<'PY'
import gzip, os, re, shutil, subprocess, sys

def defined_globals(path):
    """The global symbols that the object file defines, commons included: name -> nm type."""
    lines = subprocess.run(["nm", "-g", "--defined-only", path], check=True,
                           capture_output=True, text=True).stdout.splitlines()
    return {f[2]: f[1] for f in (line.split() for line in lines) if len(f) == 3}

def archives(leanc):
    """The archives of leanc's link line: lib<name>.a of each -l<name> in a -L directory."""
    words = subprocess.run([leanc, "--print-ldflags"], check=True,
                           capture_output=True, text=True).stdout.split()
    dirs = [words[i + 1] for i, w in enumerate(words[:-1]) if w == "-L"]
    dirs += [w[2:] for w in words if w.startswith("-L") and len(w) > 2]
    found = []
    for w in words:
        for d in dirs if w.startswith("-l") else []:
            path = os.path.join(d, "lib%s.a" % w[2:])
            if os.path.isfile(path):
                if path not in found:
                    found.append(path)
                break
    return found

def header(f, pos):
    f.seek(pos)
    h = f.read(60)
    return h[:16].decode().rstrip(), int(h[48:58].decode())

def members(archive, symbols):
    """The members of a GNU ar archive that its symbol table lists as defining one of symbols:
    (member name, offset of its header, size) -> those symbols."""
    found = {}
    with open(archive, "rb") as f:
        if f.read(8) != b"!<arch>\n":
            return found
        name, size = header(f, 8)
        if name not in ("/", "/SYM64/"):
            return found
        width = 8 if name == "/SYM64/" else 4
        body = f.read(size)
        count = int.from_bytes(body[:width], "big")
        offsets = [int.from_bytes(body[width * (i + 1):width * (i + 2)], "big") for i in range(count)]
        names = body[width * (count + 1):].split(b"\0")[:count]
        longnames = b""
        pos = 8 + 60 + size + (size & 1)
        name, size = header(f, pos)
        if name == "//":
            longnames = f.read(size)
        for offset, symbol in zip(offsets, names):
            symbol = symbol.decode()
            if symbol in symbols:
                member, msize = header(f, offset)
                if member.startswith("/") and member[1:].isdigit():
                    start = int(member[1:])
                    member = longnames[start:longnames.index(b"/\n", start)].decode()
                elif member.endswith("/"):
                    member = member[:-1]
                found.setdefault((member, offset, msize), []).append(symbol)
    return found

def row(obj, exe, leanc):
    own = defined_globals(obj)
    inits = {s for s in own if s.startswith("initialize_")}
    hits = [(a, m) for a in archives(leanc) for m in members(a, inits)]
    if not hits:
        open(exe + ".row.txt", "w").write("none\n")
        return
    if len(hits) > 1:
        sys.exit("%s: its initializer is defined by several toolchain members: %s"
                 % (obj, ", ".join("%s(%s)" % (a, m[0]) for a, m in hits)))
    archive, (member, offset, size) = hits[0]
    with open(archive, "rb") as f, open(exe + ".member.o", "wb") as copy:
        f.seek(offset + 60)
        copy.write(f.read(size))
    shared = sorted(set(own) & set(defined_globals(exe + ".member.o")))
    subprocess.run(["objcopy"] + ["--weaken-symbol=" + s for s in shared] + [exe + ".member.o", exe + ".row.o"],
                   check=True)
    weak = defined_globals(exe + ".row.o")
    if any(weak.get(s) not in ("W", "V") for s in shared):
        sys.exit("%s.row.o: objcopy left a shared symbol strong" % exe)
    if os.path.exists(exe + ".row.a"):
        os.remove(exe + ".row.a")
    subprocess.run(["ar", "rcs", exe + ".row.a", exe + ".row.o"], check=True)
    with open(exe + ".row.txt", "w") as report:
        report.write("%s(%s)\n" % (archive, member))
        report.writelines(s + "\n" for s in shared)
    print(exe + ".row.a")

def check(obj, exe):
    own = defined_globals(obj)
    used = set(subprocess.run(["nm", "-u", "--format=just-symbols", obj], check=True,
                              capture_output=True, text=True).stdout.split())
    commons = sum(1 for t in own.values() if t == "C")
    report = open(exe + ".row.txt").read().split()
    origin, weakened = (None, []) if report == ["none"] else (report[0], report[1:])
    same = lambda path: path == obj or (os.path.exists(path) and os.path.samefile(path, obj))
    # lld's map: VMA, LMA, size, alignment, then an output section, an input section (`file:(section)`,
    # indented 8) or a symbol of the input section above it (indented 16)
    line_re = re.compile(r"^ *[0-9a-f]+ +[0-9a-f]+ +[0-9a-f]+ +\d+ ( *)(\S.*)$")
    listed, provider = {}, None
    with open(exe + ".map") as m:
        for line in m:
            g = line_re.match(line)
            if not g:
                continue
            indent, text = len(g.group(1)), g.group(2)
            if indent == 8:
                provider = text.rsplit(":(", 1)[0] if ":(" in text else text
            elif indent >= 16 and (text in own or text in used):
                listed.setdefault(text, []).append(provider)
    with open(exe + ".map", "rb") as raw, gzip.open(exe + ".map.gz", "wb", compresslevel=1) as packed:
        shutil.copyfileobj(raw, packed)
    os.remove(exe + ".map")
    foreign = ["%s from %s" % (s, p) for s in sorted(own) for p in listed.get(s, []) if not same(p)]
    # a symbol of the module that the wrapper uses and does not define would run the toolchain's code
    foreign += ["%s (used, not defined by %s) from the copy %s" % (s, os.path.basename(obj), p)
                for s in sorted(used) for p in listed.get(s, []) if p.startswith(exe + ".row.a(")]
    dropped = sorted(s for s in own if s not in listed)
    extracted = [line.split("\t") for line in open(exe + ".why").read().splitlines()[1:]]
    problems = foreign[:]
    # (an archive may hold several members of one name, such as libStd.a's Basic.c.o.export: the
    # member extracted is the original when the symbol it is extracted for is one of the original's)
    if origin:
        theirs = defined_globals(exe + ".member.o")
        hits = [e[2] for e in extracted if len(e) > 2 and e[1] == origin and e[2] in theirs]
        if hits:
            problems.append("the original member %s is extracted (for %s)" % (origin, hits[0]))
        copy = [e[2] for e in extracted if len(e) > 2 and e[1].startswith(exe + ".row.a(")]
        source = "%s: %d shared symbols weakened in the copy %s.row.a, %s, the original not extracted" % (
            os.path.basename(origin), len(weakened), os.path.basename(exe),
            "extracted for %s" % copy[0] if copy else "not extracted")
    else:
        source = "no toolchain archive member defines its initializer"
    if problems:
        print("link map %s.map.gz: FAIL: %s" % (exe, "; ".join(problems)))
        sys.exit(1)
    print("link map %s.map.gz: the %d global symbols of %s (%d common) are provided by it alone%s; %s"
          % (exe, len(own), os.path.basename(obj), commons,
             " (%d not linked: %s)" % (len(dropped), " ".join(dropped[:8] + ["..."][:len(dropped) > 8]))
             if dropped else "", source))

if sys.argv[1] == "row":
    row(*sys.argv[2:5])
else:
    check(*sys.argv[2:4])
PY
}
# wrap_link OBJ EXE [OBJECTS...]: links OBJ with OBJECTS and leanc's archives into EXE by the
# rule above (no --allow-multiple-definition) and checks the link map.
wrap_link() {
  wl_obj=$1; wl_exe=$2; shift 2
  rm -f "$wl_exe" "$wl_exe".map "$wl_exe".map.gz "$wl_exe".why "$wl_exe".row.* "$wl_exe".member.o
  wl_row=$(one_definition row "$wl_obj" "$wl_exe" "$leanc") || return 1
  # shellcheck disable=SC2086
  "$leanc" "$wl_obj" "$@" $wl_row "-Wl,-Map=$wl_exe.map" "-Wl,--why-extract=$wl_exe.why" -o "$wl_exe" || return 1
  one_definition check "$wl_obj" "$wl_exe"
}
# `wrap-run.sh --link OBJ EXE [OBJECTS...]`: that link alone (tests/wrap-run-duplicate.sh)
if [ "${1-}" = --link ]; then
  shift
  wrap_link "$@"
  exit $?
fi

mkdir -p "$out/wrap"
cc -O2 -DNDEBUG -DLEAN_COMPCERT -I "$include" -c audit/compcert/lean_is_scalar_compcert.c \
  -o "$out/wrap/lean_is_scalar_compcert.o"
checks=0
failed=0
run() {
  x=$1; expected=$2; entry=${3-}
  checks=$((checks + 1))
  dir=$out/wrap/$x
  rm -rf "$dir"; mkdir -p "$dir"
  cp "$out/c/$x.c" "$dir/$x.c"
  if [ -n "$entry" ]; then set -- "$entry"; else set --; fi
  if ! python3 audit/bridge/frontend/wrap-main.py "$ccomp" "$flags" "$dir/$x.c" "$@" > "$dir/${x}Wrap.c"; then
    echo "$x: wrap-main.py failed"; failed=$((failed + 1)); return 0
  fi
  if ! python3 audit/bridge/frontend/wrap-main.py --check "$dir/$x.c" "$dir/${x}Wrap.c" "$@"; then
    echo "$x: wrap-main.py --check failed"; failed=$((failed + 1)); return 0
  fi
  if ! python3 audit/bridge/frontend/wrap-main.py --test "$ccomp" "$flags" "$dir/$x.c" "$@" > "$dir/test.out" 2>&1; then
    cat "$dir/test.out"; echo "$x: wrap-main.py --test failed"; failed=$((failed + 1)); return 0
  fi
  echo "$x: $(tail -n 1 "$dir/test.out")"
  if ! cmp -s "$dir/$x.c" "$out/c/$x.c"; then echo "$x: the copy differs"; failed=$((failed + 1)); return 0; fi
  modules=$(modules_of "$dir/$x.c")
  # shellcheck disable=SC2046
  if ! lake build --no-build $(for m in $modules; do printf '+%s:o.export ' "$m"; done) > "$dir/lake.log" 2>&1; then
    echo "$x: the object files of its imports are not up to date (see $dir/lake.log)"; failed=$((failed + 1)); return 0
  fi
  objects=$(for m in $modules; do printf "$root/.lake/build/ir/%s.c.o.export " "$(echo "$m" | tr . /)"; done)
  # shellcheck disable=SC2086
  if ! { "$ccomp" $flags -c "$dir/${x}Wrap.c" -o "$dir/${x}Wrap.o" &&
         wrap_link "$dir/${x}Wrap.o" "$dir/${x}Wrap" "$out/wrap/lean_is_scalar_compcert.o" $objects; } \
       > "$dir/build.log" 2>&1; then
    echo "$x: does not compile or link, or its link map shows another provider"; cat "$dir/build.log"; failed=$((failed + 1)); return 0
  fi
  echo "$x: $(echo $modules | wc -w) linked repository modules"
  echo "$x: $(grep '^link map ' "$dir/build.log" | tail -n 1)"
  set +e
  env -u LEAN_NUM_THREADS "$dir/${x}Wrap" > "$dir/run.out" 2>&1
  code=$?
  set -e
  if [ "$code" -eq "$expected" ]; then
    echo "$x: exit $code (expected $expected): ok"
  else
    echo "$x: exit $code (expected $expected): FAIL"; failed=$((failed + 1))
  fi
  # the include form: X.c itself, included by <X>Inc.c beside it
  checks=$((checks + 1))
  if ! python3 audit/bridge/frontend/wrap-main.py --include "$ccomp" "$flags" "$dir/$x.c" "$@" > "$dir/${x}Inc.c" \
      2> "$dir/inc.log"; then
    cat "$dir/inc.log"; echo "$x (include form): wrap-main.py --include failed"; failed=$((failed + 1)); return 0
  fi
  echo "$x (include form): $(tail -n 1 "$dir/inc.log" | sed 's/^wrap-main.py --include: [^ ]* -> include form: //')"
  if ! cmp -s "$dir/${x}Inc.c" "$out/c/${x}Wrap.c"; then
    echo "$x (include form): $dir/${x}Inc.c is not $out/c/${x}Wrap.c (diff-asm.sh's wrapper, which c4.sh checks)"
    failed=$((failed + 1)); return 0
  fi
  echo "$x (include form): sha256 $(sha256sum < "$dir/${x}Inc.c" | cut -c1-64) $dir/${x}Inc.c, $(sha256sum < "$out/c/${x}Wrap.c" | cut -c1-64) $out/c/${x}Wrap.c: identical"
  # shellcheck disable=SC2086
  if ! { "$ccomp" $flags -c "$dir/${x}Inc.c" -o "$dir/${x}Inc.o" &&
         wrap_link "$dir/${x}Inc.o" "$dir/${x}Inc" "$out/wrap/lean_is_scalar_compcert.o" $objects; } \
       > "$dir/build-inc.log" 2>&1; then
    echo "$x (include form): does not compile or link, or its link map shows another provider"; cat "$dir/build-inc.log"; failed=$((failed + 1)); return 0
  fi
  echo "$x (include form): $(grep '^link map ' "$dir/build-inc.log" | tail -n 1)"
  if ! cmp -s "$dir/$x.c" "$out/c/$x.c"; then echo "$x (include form): the copy differs"; failed=$((failed + 1)); return 0; fi
  set +e
  env -u LEAN_NUM_THREADS "$dir/${x}Inc" > "$dir/run-inc.out" 2>&1
  code=$?
  set -e
  if [ "$code" -eq "$expected" ]; then
    echo "$x (include form): exit $code (expected $expected): ok"
  else
    echo "$x (include form): exit $code (expected $expected): FAIL"; failed=$((failed + 1))
  fi
}
run ToneOf 20 "lp_leanCodegen_LeanCodegen_EndToEnd_ToneOf_toneOf((uint8_t) 1)"
run ExitSeven 7
certify_runs=0
if [ -f "$out/c/certify-runs.txt" ]; then
  while read -r cr_s cr_n cr_m cr_f cr_entry; do
    certify_runs=$((certify_runs + 1))
    echo "$cr_s: certify row ($cr_m, $cr_f)"
    if [ "$cr_entry" = - ]; then run "$cr_s" "$cr_n" < /dev/null; else run "$cr_s" "$cr_n" "$cr_entry" < /dev/null; fi
  done < "$out/c/certify-runs.txt"
fi
echo "# wrap-run: $checks wrappers (edited copy and include form; $certify_runs certify rows), $failed failed"
[ "$failed" -eq 0 ]
