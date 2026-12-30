#!/usr/bin/env python3
"""Certify a list of modules, several at a time, and keep one JSON report for each of them.

    lake build CertiLean CertiLeanCertify certify
    python3 scripts/run_census.py census

writes census/<Module>.json, the report of `certify --json --blockers`, for every module of Init and Std
that the toolchain has. Use `--library Lean` or `--library Lake` in separate output directories
to measure those libraries instead. Use `--toolchain` for every installed Lean module, including
the standalone compiler tools and LakeMain. `--modules FILE` names other modules, one on each line. Everything after `--` goes
to certify, except selection flags, `--plan`, `--against` and `--strict`.
Use `--plans DIR` to try the call graphs recorded in DIR/<Module>.json first. Use `--timings` when
making the seed reports. Missing files leave the search unchanged. Every proof is checked again.
Use `certify --strict` directly to enforce trust and certification policy. This runner checks collection only.

The longest modules start first. Their times come from scripts/census-times.tsv, which has the processor
seconds, the memory and the number of functions of each module in an earlier run. A run writes
census/times.tsv in the same form, and `--times FILE` reads it the next time. A module of more than about
--part-seconds runs in parts (`certify --shard I/N`), and scripts/join_shards.py makes one report of them.
--batch-shards N lets up to N sibling parts share their module preparation. Each retains its own
proof budgets. The batch has one wall and memory limit. If it fails, its parts run separately.
The first part records the shared process time, memory and diagnostics in progress.log.

certify writes its report at the end, so a run that is stopped leaves nothing. A part is stopped when it
runs longer than --wall seconds or needs more than --part-memory gigabytes. Its functions then run again
in smaller parts, in the end one by one, so one large function does not cost the others of its module. A
function that is stopped alone runs once more with certify's smaller limits (`--linked-heartbeats 300000`),
and the report of its module says so in the field `smallerLimits`. A part starts only when --memory has room
for what it is expected to need: the memory in the table, or else an estimate for one kernel check at
certify's ceiling (`--kernel-heartbeats`, 25 GB by default). When the machine runs short of memory, the
part that is furthest above its expectation stops and waits for room. When workers are idle, a long part is
also run in smaller parts, and what is finished first counts.

census/progress.log has a line for each part that ended, stopped or was divided. The last line of the output
names the longest part and those that were divided, for the choice of --part-seconds and --workers in the
next run. census/missing.tsv lists every module and every function without a report, with the reason. It is
made from the reports and from census/<Module>.failed, which has the reason for a module without one. The
exit code is 1 when a limit or a crash is the reason for one of them.

After an interruption the same command goes on with what is left. To run a module again, delete its report
or its .failed file.

All reports of a directory are of one build. census/build.txt has the options of certify and digests of the
contents of what it reads: certify itself and the manifest of the package, the source of each listed module, and
the compiled files of all modules that these sources and certify's library import, directly or not, also those of
other packages and of the toolchain. It has the sources of the modules that the listed ones import as well, for
commands that read them. Each file is read once, so its digest and its imports are those of the same contents. A
run refuses a directory when one of these files has changed since the reports in it were made, and says which, and
also when build.txt has no line for a file that a report, a reason or a part in the directory depends on. Before
the results of the parts that have ended are taken, the same files are compared by inode, size and time, and a
change ends the run. A source or a compiled file whose imports the script cannot read to the end is an error. This
does not see:
* what a module reads while it elaborates except these files, such as the C file that `certilean_module`
  compares with, a file of `include_str` or an environment variable;
* the shared libraries of the system, and changes of this script and of scripts/join_shards.py;
* a file that changed during a run and has the inode, size and time of before, because they were set back or
  because it was written twice within one tick of the clock;
* what others write into the directory: reports, lines of build.txt, or a second run that starts there at the same
  moment.

The report of a module that ran in parts can differ from that of one run in these points:
* Each part has budgets of its own for certify's repeated decisions (`--publication-budget`), so a function
  can get a decision that a run of the whole module skips. The last column of progress.log counts the
  decisions that a budget skipped. Where it is 0 for all parts, the budgets made no difference.
* certify checks simple constants of a module in groups, here those of a part. So the certificate of such a
  constant can name the program of another group.
* A function in `smallerLimits` or in missing.tsv was stopped by a limit of this script. A run without the
  limit may certify it.
* Which parts a limit or an idle worker divides depends on the machine. So two runs can have different
  parts, and a function whose checks take almost all the heartbeats that certify allows can pass in one only.
"""

import argparse
import ctypes
import hashlib
import json
import os
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import re
import shlex
import signal
import struct
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import join_shards  # noqa: E402

LEAST = ["--linked-heartbeats", "300000"]
"""The smaller limits for a function that was stopped alone: certify's default, without its increase by size."""
CEILING = 200000
"""certify's default for `--kernel-heartbeats`, the most thousand steps of one kernel check."""
FEW = 16
"""A stopped part of at most this many functions is divided into single functions, a larger one into 8 parts."""
GIVE_UP = 12
"""When this many parts of a module were stopped and none has finished, no further part of it starts."""
HELP_AFTER = 300
"""The seconds after which idle workers take a running part apart."""
PATIENCE = 600
"""The seconds for which smaller parts may pass one that waits for room."""
SELECTORS = {"--shard", "--shards", "--functions"}
"""The options with which certify leaves functions out. Only the driver gives them."""
COMPILED = [".olean", ".olean.server", ".olean.private", ".ir", ".ir.sig"]
"""The endings of the compiled files of a module that Lean loads."""
LIBRARY = "CertiLean"
"""The module that imports all of certify's library."""
FIRST = ("a-zA-Z_\u00c0-\u00d6\u00d8-\u00f6\u00f8-\u017f\u0391-\u039f\u03a1\u03a2\u03a4-\u03a9\u03b1-\u03ba"
         "\u03bc-\u03fb\u1f00-\u1ffe\u2100-\u214f\U0001d49c-\U0001d59f")
"""The characters with which a part of a name starts in Lean 4.37 (`isIdFirst`)."""
REST = FIRST + "0-9'!?\u1d62-\u1d6a\u2080-\u2089\u2090-\u209c\u2c7c"
"""The characters that can follow in it (`isIdRest`)."""
NAME = re.compile(r"(?:«[^»]*»|[{0}][{1}]*)(?:\.(?:«[^»]*»|[{0}][{1}]*))*".format(FIRST, REST))
"""A name in a source, as far as Lean's parser reads one."""
HEADER = {"module", "prelude", "public", "meta", "import", "all"}
"""The words of a header, which are no names."""
DONE, DIVIDED = "done", ", divided"
LOG = ["time", "module", "part", "result", "seconds", "processor", "gigabytes", "functions", "certified", "skipped"]


class Part:
    """The functions at the places I, I+N, I+2N, ... of a module in report order, as `--shard I/N` takes them."""

    def __init__(self, module, index=1, count=1, parent=None):
        self.module, self.index, self.count, self.parent = module, index, count, parent
        self.label = f"{index}/{count}"
        self.file = f"{module.name}.shard-{index}-{count}"
        self.children = []
        self.batch = []  # sibling leaves started in the same process
        self.solo = False  # retry an interrupted batch individually
        self.result = None  # DONE, or the reason why there will be no report
        self.why = None  # why it runs with the smaller limits, when it does
        self.process = None
        self.room = module.room
        self.used = self.shared = self.peak = self.started = 0

    def divide(self, ways):
        self.children = [Part(self.module, self.index + self.count * k, self.count * ways, self) for k in range(ways)]
        return self.children

    def size(self):
        """The number of its functions, as far as the module's is known."""
        return None if self.module.functions is None else len(range(self.index - 1, self.module.functions, self.count))

    def seconds(self):
        """The time that it is expected to take. An unknown one counts as the longest."""
        return float("inf") if self.module.seconds is None else self.module.seconds / self.count

    def complete(self):
        return self.result == DONE or bool(self.children) and all(c.complete() for c in self.children)

    def over(self):
        """Whether nothing more will come: it has a result, or all parts that took its place have one."""
        return self.process is None and (self.result is not None or
                                         bool(self.children) and all(c.over() for c in self.children))

    def leaves(self):
        """The fewest parts with results that stand for it."""
        if self.result is not None or not self.children:
            return [self]
        return [leaf for child in self.children for leaf in child.leaves()]

    def below(self):
        return [part for child in self.children for part in [child, *child.below()]]


class Module:
    def __init__(self, name, unknown, seconds=None, gigabytes=None, functions=None):
        self.name, self.seconds, self.functions = name, seconds, functions
        self.room = unknown if gigabytes is None else 1.1 * gigabytes + 0.2
        self.stops = self.finished = 0
        self.root = Part(self)

    def learn(self, report):
        """A report of a part says how many functions the module has."""
        self.functions = report["allFunctions"]["number"] if "shard" in report else len(report["functions"])
        self.finished += 1


def read_times(path):
    """The rows of a table of times: the module, then its seconds, gigabytes and functions, empty when unknown."""
    table = {}
    for line in Path(path).read_text(encoding="utf-8").splitlines():
        if line and not line.startswith("#"):
            name, *numbers = line.split("\t")
            seconds, gigabytes, functions = (numbers + [""] * 3)[:3]
            table[name] = (float(seconds) if seconds else None, float(gigabytes) if gigabytes else None,
                           int(functions) if functions else None)
    return table


def write_times(path, table):
    lines = ["# module\tprocessor seconds\tgigabytes\tfunctions"]
    for name, row in sorted(table.items()):
        lines.append("\t".join([name] + ["" if value is None else f"{value:.{digits}f}"
                                         for value, digits in zip(row, (0, 1, 0))]))
    replace(path, "\n".join(lines) + "\n")


def replace(path, text):
    """Write a file so that a reader sees the old one or the whole new one."""
    with tempfile.NamedTemporaryFile("w", encoding="utf-8", dir=path.parent, delete=False) as out:
        out.write(text)
    os.chmod(out.name, 0o644)
    os.replace(out.name, path)


def used_memory(pids):
    """The gigabytes that each running process has for itself, and those of the library files that all of them
    share. Outside Linux, all its memory counts as its own."""
    if Path("/proc/self/status").exists():
        used = {}
        for pid in pids:
            try:
                text = Path(f"/proc/{pid}/status").read_text()
            except OSError:
                text = ""
            sizes = dict(re.findall(r"^(RssAnon|RssFile):\s+(\d+) kB", text, re.M))
            if len(sizes) == 2:  # a process that ended has none
                used[pid] = int(sizes["RssAnon"]) / 2 ** 20, int(sizes["RssFile"]) / 2 ** 20
        return used
    if not pids:
        return {}
    rows = subprocess.run(["ps", "-o", "pid=,rss=", "-p", ",".join(map(str, pids))], stdout=subprocess.PIPE,
                          universal_newlines=True).stdout.split()
    return {int(pid): (int(size) / 2 ** 20, 0.0) for pid, size in zip(rows[::2], rows[1::2])}


def free_memory():
    """The gigabytes that the machine can still give, or None where this is not known."""
    try:
        return int(re.search(r"^MemAvailable:\s+(\d+)", Path("/proc/meminfo").read_text(), re.M)[1]) / 2 ** 20
    except (OSError, TypeError):
        return None


def all_memory():
    """The gigabytes for this process and its children: the free memory, or less by a control group."""
    sizes = [free_memory() or os.sysconf("SC_PAGE_SIZE") * os.sysconf("SC_PHYS_PAGES") / 2 ** 30]
    try:
        groups = Path("/proc/self/cgroup").read_text().splitlines()
    except OSError:
        groups = []
    for line in groups:
        _, controllers, path = line.split(":", 2)
        if controllers in ("", "memory"):
            base, name = (("/sys/fs/cgroup", "memory.max") if not controllers else
                          ("/sys/fs/cgroup/memory", "memory.limit_in_bytes"))
            for group in [Path(path), *Path(path).parents]:
                try:
                    sizes.append(int(Path(f"{base}{group}/{name}").read_text()) / 2 ** 30)
                except (OSError, ValueError):
                    pass
    return min(sizes)


def ceiling_memory(options):
    """An estimate of the gigabytes that a part takes for itself when a kernel check reaches the ceiling that these
    options of certify give: 1 for the module, and for the check 24 bytes a heartbeat at five heartbeats a step. A
    step takes about two to 6.5, so at the default ceiling the check itself takes 10 to 31."""
    given = re.search(r"--kernel-heartbeats (\d+)", " ".join(options))
    steps = int(given[1]) if given else CEILING
    return 1 + 120e-6 * steps if steps else float("inf")


def with_parent():
    """In a new process on Linux: end when the driver ends, however that happens."""
    try:
        ctypes.CDLL(None).prctl(1, signal.SIGKILL)
    except (OSError, AttributeError):
        pass


def environment(root):
    """The environment of `lake exe certify`, with no backtraces, which can fill a disk."""
    env = dict(os.environ)
    if not {"LEAN_PATH", "LEAN_SYSROOT"} <= set(env):
        env["PATH"] = os.pathsep.join([env.get("PATH", ""), str(Path.home() / ".elan/bin")])
        show = "import json, os; print(json.dumps(dict(os.environ)))"
        env = json.loads(subprocess.run(["lake", "env", sys.executable, "-c", show], cwd=root, env=env, check=True,
                                        stdout=subprocess.PIPE).stdout.splitlines()[-1])
    return {"LEAN_NUM_THREADS": "1", **env, "LEAN_BACKTRACE": "0"}


def toolchain_modules(env, roots=("Init", "Std")):
    """List installed modules. With roots=None include every toolchain root and standalone module."""
    library = Path(env["LEAN_SYSROOT"]) / "lib/lean"
    files = library.rglob("*.olean") if roots is None else (
        path for root in roots for path in [library / f"{root}.olean", *(library / root).rglob("*.olean")])
    return sorted(".".join(path.relative_to(library).with_suffix("").parts) for path in files)


def module_path(name):
    """The path of a module below a directory, from its name as Lean prints it."""
    part = r"(?:«[^»]*»|[^.«»]+)"
    if not re.fullmatch(rf"{part}(?:\.{part})*", name):
        raise ValueError(f"{name} is not the name of a module")
    return "/".join(quoted or plain for quoted, plain in re.findall(r"«([^»]*)»|([^.«»]+)", name))


def source_imports(data, path):
    """The paths of the modules that a source imports, with the `Init` that Lean adds. `data` are its bytes, and
    `path` is for the errors.

    It reads the header by Lean's grammar (`Lean.Parser.Module.header`): `module` and `prelude`, each at most once,
    and then imports, up to the first other word or sign, where the commands start. As for Lean, a carriage return
    ends a line only before a line feed. A comment without an end and an import whose name does not end with a space,
    a comment or the file are errors, so that no import is overlooked."""
    text, at = data.decode().replace("\r\n", "\n"), 0

    def unknown(why):
        return ValueError(f"the imports of {path} are not known: line {text.count(chr(10), 0, at) + 1} has {why}")

    def word():
        """The next name or word of the header, after spaces and comments, or nothing where something else is."""
        nonlocal at
        while True:
            at = re.compile(r"(?:[ \t\r\n]|--.*)*").match(text, at).end()
            if not text.startswith("/-", at) or text.startswith(("/--", "/-!"), at):  # these two are commands
                read = NAME.match(text, at)
                at = read.end() if read else at
                return read[0] if read else ""
            depth, inside = 1, at + 3  # Lean skips the first character, also when it is that of a comment inside
            while depth:
                mark = re.compile(r"/-|-/").search(text, inside)
                if not mark:
                    raise unknown("a comment without an end")
                depth, inside = depth + (1 if mark[0] == "/-" else -1), mark.end()
            at = inside

    found, next_word = set(), word()
    if next_word == "module":
        next_word = word()
    if next_word == "prelude":
        next_word = word()
    else:
        found.add("Init")
    while True:
        for before in ("public", "meta"):
            if next_word == before:
                next_word = word()
        if next_word != "import":
            return found
        name = word()
        if name == "all":
            name = word()
        if not name or name in HEADER or not re.compile(r"[ \t\r\n]|--|/-|\Z").match(text, at):
            raise unknown("an import whose name this script cannot read")
        found.add(module_path(name))
        next_word = word()


def compiled_imports(data, path):
    """The paths of the modules that a compiled module imports, from the bytes `data` of its .olean file.

    The file has Lean's objects as they lie in memory: a header, with the address of the first byte at 80 and that
    of the root object at 96, and then the objects. Each starts with 8 bytes, whose last four have its size, the
    number of its pointers and its tag. The root is a `ModuleData`, with the array of its imports first, and each
    `Import` has its module's name first. Any other format is an error, so that no import is overlooked."""
    root_shape, import_shape, name_shape = (72, 7, 0), (24, 1, 0), (32, 2, 1)
    array_shape, string_shape = (1, 0, 246), (1, 0, 249)

    def words(address, shape, number=1, skip=0):
        place = address - base
        if not 104 <= place <= len(data) - 8 or struct.unpack_from("<HBB", data, place + 4) != shape:
            raise ValueError("it has an object of another shape")
        return struct.unpack_from(f"<{number}Q", data, place + 8 + 8 * skip)

    def name(address):
        parts = []
        while address != 1:  # the anonymous name
            address, text = words(address, name_shape, 2)
            size, = words(text, string_shape)
            start, end = text - base + 32, text - base + 31 + size
            if not start <= end < len(data):
                raise ValueError("it ends inside a name")
            parts.append(data[start:end].decode())
        return "/".join(reversed(parts))

    try:
        if data[:6] != b"olean\x04":
            raise ValueError("it has another version of the format")
        base, _, root = struct.unpack_from("<3Q", data, 80)
        array, = words(root, root_shape)
        number, = words(array, array_shape)
        return {name(*words(item, import_shape)) for item in words(array, array_shape, number, 2)}
    except (ValueError, struct.error) as error:
        raise ValueError(f"the imports of {path} are not known, since it is not as Lean 4.37.0 writes it: {error}")


def stamp(path):
    """What tells without reading it that a file was written again, appeared or is gone."""
    try:
        state = os.stat(path)
        return state.st_ino, state.st_size, state.st_mtime_ns
    except OSError:
        return None


def parallel(function, items):
    """The results of a function that reads files, for these items, eight at a time."""
    with ThreadPoolExecutor(8) as pool:
        return list(pool.map(function, items))


class Files:
    """The files that reports depend on (see the docstring of this script), as they are when each is read, once.

    `digests` has the digest of the bytes of each path, or `none` without a file, and the imports of a module come
    from the same bytes. `stamps` has the stamp of each path from before it was read. So as long as these stamps are
    those of the paths, both are right."""

    def __init__(self, root, env, certify, plans=None):
        self.plans = plans
        self.root, self.certify = Path(root), Path(certify)
        toolchain = [Path(env["LEAN_SYSROOT"])] if "LEAN_SYSROOT" in env else []

        def listed(variable):
            return [self.root / place for place in env.get(variable, "").split(os.pathsep) if place]

        self.compiled_places = [*listed("LEAN_PATH"), *(path / "lib/lean" for path in toolchain)]
        self.source_places = list(dict.fromkeys([
            self.root, self.root / "tests", *(path / "src/lean/lake" for path in toolchain),
            *(path / "src/lean" for path in toolchain), *listed("LEAN_SRC_PATH")]))
        self.stamps, self.digests, self.place, self.known = {}, {}, {}, {}

    def read(self, path):
        """The bytes of a file, or None without one."""
        self.stamps.setdefault(path, stamp(path))
        try:
            data = path.read_bytes()
        except (FileNotFoundError, NotADirectoryError):
            data = None
        self.digests[path] = "none" if data is None else hashlib.sha256(data).hexdigest()
        return data

    def compiled(self, module):
        """The compiled files of a module. Lean takes all modules with one first name component from the first place
        that has such a module. The places before it are watched, since what appears there comes first."""
        first, chosen = module.split("/")[0], []
        if first not in self.place:
            for place in self.compiled_places:
                before = {path: stamp(path) for path in (place / first, place / f"{first}.olean")}
                if (place / first).is_dir() or (place / f"{first}.olean").exists():
                    chosen = [place]
                    break
                self.stamps.update(before)
            self.place[first] = chosen
        return [place / (module + end) for place in self.place[first] for end in COMPILED]

    def sources(self, module):
        """The places of the source of a module: those where certify looks for it, in its order, and then those where
        its commands do."""
        return [place / f"{module}.lean" for place in self.source_places]

    def imports(self, paths, find):
        """What `find` finds in the first of these paths that has a file: the modules that it imports."""
        if paths and paths[0] not in self.known:
            found = next(((data, path) for path in paths for data in [self.read(path)] if data is not None), None)
            self.known[paths[0]] = find(*found) if found else set()
        return self.known[paths[0]] if paths else set()

    def closure(self, modules):
        """These modules and all that they import, by the compiled files."""
        found, left = set(), set(modules)
        while left:
            found |= left
            files = [self.compiled(module)[:1] for module in left]
            left = set().union(*parallel(lambda paths: self.imports(paths, compiled_imports), files)) - found
        return found

    def names(self, modules):
        """The names in build.txt of all that the reports of these modules depend on: `A/B.lean` for the source of
        A.B, `A/B.olean` for its compiled files and `bin/certify`."""
        listed = {module_path(name) for name in modules}
        imported = self.closure(name for module in listed
                                for name in self.imports(self.sources(module), source_imports))
        plans = {f"plan/{name}.json" for name in modules} if self.plans else set()
        return {"bin/certify", *plans, *(f"{module}.lean" for module in listed | imported),
                *(f"{module}.olean" for module in imported | self.closure([LIBRARY]))}

    def digest(self, name):
        """One digest of the files with a name of build.txt, which says also which of them do not exist."""
        if name.startswith("plan/") and name.endswith(".json"):
            if not self.plans:
                return "no plan directory"
            path = self.plans / name[5:]
            self.read(path)
            return self.digests[path]
        paths = [self.certify, self.root / "lake-manifest.json"] if name == "bin/certify" else \
            self.sources(name[:-5]) if name.endswith(".lean") else self.compiled(name[:-6])
        for path in paths:
            if path not in self.digests:
                self.read(path)
        return hashlib.sha256("\n".join(self.digests[path] for path in paths).encode()).hexdigest()

    def changed(self):
        return any(stamp(path) != before for path, before in self.stamps.items())


class Census:
    """The parts that wait and run, and the files of the run."""

    def __init__(self, out, modules, table, certify, options=(), root=HERE.parent, env=None, workers=1, memory=None,
                 part_memory=34.0, part_seconds=600.0, wall=3600.0, tick=0.5, batch_shards=1, plans=None):
        if not 1 <= batch_shards <= FEW:
            raise ValueError(f"batch_shards must be between 1 and {FEW}")
        self.batch_shards = batch_shards
        if "--plan" in options:
            raise ValueError("use --plans DIR to select a report for each module")
        self.plans = Path(plans).resolve() if plans is not None else None
        if "--strict" in options:
            raise ValueError("run certify --strict directly to enforce policy, including on a resumed census")
        if "--against" in options:
            raise ValueError("compare complete modules directly with certify --against")
        if SELECTORS & set(options):
            raise ValueError(f"{' and '.join(sorted(SELECTORS & set(options)))} would leave functions out")
        self.out, self.parts, self.root = Path(out).resolve(), Path(out).resolve() / "parts", Path(root)
        self.certify, self.options, self.env = certify, ["--json", "--blockers", *options], env
        if self.plans and (not self.plans.is_dir() or self.plans == self.out):
            raise ValueError("--plans needs a directory separate from the output")
        self.workers, self.part_seconds, self.wall, self.tick = workers, part_seconds, wall, tick
        self.memory = memory or 0.9 * all_memory()
        self.part_memory = min(part_memory, self.memory)
        unknown = min(ceiling_memory(options), self.part_memory)
        self.reserve = 0.05 * (free_memory() or 0)
        self.table, self.costs = dict(table), {}
        self.waiting, self.running, self.passed = [], [], None
        self.ready = {}  # the parts that have ended, with their exit codes, until their results are taken
        self.parts.mkdir(parents=True, exist_ok=True)
        self.same_build(modules)
        self.read_log()
        self.lost = self.read_missing()
        self.write_missing()
        self.modules = [Module(name, unknown, *self.table.get(name, ())) for name in modules]
        self.open = [m for m in self.modules
                     if not any((self.out / f"{m.name}.{end}").exists() for end in ("json", "failed"))]
        for module in self.open:
            self.plan(module)
        self.waiting.sort(key=Part.seconds, reverse=True)

    # Files

    def lines(self, name):
        path = self.out / name
        return path.read_text(encoding="utf-8").splitlines() if path.exists() else []

    def same_build(self, modules):
        """Results of two builds or with other options must not meet in one directory: build.txt has to have a line
        for all that those in it depend on, and all its lines have to be right now."""
        rows = [line.split("\t") for line in self.lines("build.txt")]
        if any(len(row) != 2 for row in rows) or len({row[0] for row in rows}) < len(rows):
            raise ValueError(f"{self.out / 'build.txt'} is not as this version of the script writes it, so it does not "
                             f"say of which build the results are. Give a new directory")
        old, files = dict(rows), Files(self.root, self.env or os.environ, self.certify[-1], self.plans)
        found = [re.fullmatch(r"(.+?)(\.shard-\d+-\d+)?\.(json|failed|why)", path.name)
                 for path in [*self.out.iterdir(), *self.parts.iterdir()]]
        results = sorted({match[1] for match in found if match})
        needed = files.names(results) if results else set()
        names = files.names(modules) | needed | set(old)
        made = dict(zip(names, parallel(files.digest, names)))
        self.hints = {name: self.plans / f"{name}.json" for name in modules
                      if self.plans and made[f"plan/{name}.json"] != "none"}
        made["bin/certify"] += " " + " ".join(map(shlex.quote, self.options))
        changed = sorted(name for name in old if made[name] != old[name])
        if changed:
            raise ValueError(f"{self.out} has reports of another build or with other options ({self.few(changed)})")
        lacking = sorted(needed - set(old))
        if lacking:
            raise ValueError(f"{self.out} has results for {self.few(results)}, but build.txt has no line for "
                             f"{self.few(lacking)}, so it does not say of which build they are. Give a new directory, "
                             f"or delete these results there and in {self.parts}, and the modules run again")
        if results and files.changed():
            raise ValueError("a file changed while this read them, so they do not say of which build the results are. "
                             "Start again")
        replace(self.out / "build.txt", "".join(f"{name}\t{value}\n" for name, value in sorted(made.items())))
        self.files = files

    @staticmethod
    def few(names):
        return ", ".join(names[:10]) + (f" and {len(names) - 10} more" if len(names) > 10 else "")

    def read_missing(self):
        """What has no report, by module, from the files of the modules that are finished."""
        lost = {path.stem: [(path.stem, "all", path.read_text(encoding="utf-8").strip())]
                for path in self.out.glob("*.failed")}
        for path in self.out.glob("*.json"):
            text = path.read_bytes()
            if b'"missing":' in text:  # few reports have this field, and to read them all takes long
                rows = json.loads(text).get("missing", [])
                lost[path.stem] = [(path.stem, row["shard"], row["reason"]) for row in rows]
        return lost

    def write_missing(self):
        replace(self.out / "missing.tsv", "".join("\t".join(row) + "\n" for _, rows in sorted(self.lost.items())
                                                  for row in rows))

    def read_log(self):
        for line in self.lines("progress.log"):
            row = dict(zip(LOG, line.split("\t")))
            if row["result"] == DONE:
                self.costs[row["module"], row["part"]] = (float(row["processor"]), float(row["gigabytes"]))
        if not self.lines("progress.log"):
            replace(self.out / "progress.log", "\t".join(LOG) + "\n")
        elif (self.out / "times.tsv").exists():
            self.table.update(read_times(self.out / "times.tsv"))

    def log(self, part, result, rows=(), skipped=""):
        seconds = time.monotonic() - part.started if part.started else 0
        processor, gigabytes = self.costs.get((part.module.name, part.label), (0, part.peak))
        row = [time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()), part.module.name, part.label, result,
               f"{seconds:.0f}", f"{processor:.0f}", f"{gigabytes:.1f}", *(map(str, rows) if rows else ("", "")),
               str(skipped)]
        with open(self.out / "progress.log", "a", encoding="utf-8") as log:
            log.write("\t".join(row) + "\n")

    def path(self, part, suffix):
        return self.parts / (part.file + suffix)

    # Planning

    def plan(self, module):
        """The parts of a module: those of an interrupted run, or as many as its time asks for."""
        known = {}
        for path in self.parts.glob(module.name + ".shard-*"):
            match = re.fullmatch(r"\.shard-(\d+)-(\d+)\.(json|why|failed)", path.name[len(module.name):])
            if match:
                known.setdefault((int(match[1]), int(match[2])), {})[match[3]] = path
        if known:
            return self.restore(module.root, known)
        ways = 1
        if module.seconds and module.seconds > 1.5 * self.part_seconds:
            ways = min(-int(-module.seconds // self.part_seconds), module.functions or 16)
        self.waiting += module.root.divide(ways) if ways > 1 else [module.root]

    def restore(self, part, known):
        files = known.get((part.index, part.count), {})
        inside = [n for i, n in known if n > part.count and n % part.count == 0 and (i - part.index) % part.count == 0]
        if "why" in files:
            part.why = files["why"].read_text(encoding="utf-8")
        if "json" in files:
            part.result = DONE
            part.module.learn(json.loads(files["json"].read_bytes()))
        elif "failed" in files:
            part.result = files["failed"].read_text(encoding="utf-8")
        elif inside and not files:
            for child in part.divide(min(inside) // part.count):
                self.restore(child, known)
        else:
            self.waiting.append(part)

    # Running

    def clean_parts(self, completed):
        """Leave interrupted modules outside this run resumable."""
        for path in self.parts.iterdir():
            match = re.fullmatch(r"(.+)\.shard-\d+-\d+\.(json|failed|why|err|tmp)", path.name)
            if match and match[1] in completed:
                path.unlink()

    def run(self):
        """Run all parts. Returns whether a limit or a crash left a module or a function without a report."""
        # A prior run may have stopped between publishing a report and removing its shards.
        self.clean_parts({m.name for m in self.modules} - {m.name for m in self.open})
        shown = time.monotonic()
        try:
            for module in list(self.open):
                self.settle(module.root)
            while self.waiting or self.running:
                self.fill()
                time.sleep(self.tick)
                self.watch()
                if time.monotonic() - shown > 60:
                    shown = time.monotonic()
                    self.show()
        finally:
            for part in list(self.running):
                self.stop(part)
            write_times(self.out / "times.tsv", self.table)
        if not any(self.parts.iterdir()):
            self.parts.rmdir()
        return any(not reason.startswith("refused") for rows in self.lost.values() for *_, reason in rows)

    def show(self):
        done = len(self.modules) - len(self.open)
        print(f"{time.strftime('%H:%M:%S')} {done} of {len(self.modules)} modules, {len(self.running)} parts running, "
              f"{len(self.waiting)} waiting, {sum(p.used for p in self.running):.0f} GB", flush=True)
        write_times(self.out / "times.tsv", self.table)

    def summary(self):
        """The longest part, and the parts that were divided while they ran: a next run can take these smaller."""
        rows = [dict(zip(LOG, line.split("\t"))) for line in self.lines("progress.log")[1:]]
        rows.sort(key=lambda row: float(row["seconds"]), reverse=True)
        longest = next((f"{row['module']} {row['part']} with {row['seconds']} s" for row in rows
                        if row["result"] == DONE), "none")
        divided = [f"{row['module']} {row['part']} after {row['seconds']} s ({row['result'][:-len(DIVIDED)]})"
                   for row in rows if row["result"].endswith(DIVIDED)]
        more = f" and {len(divided) - 10} more in progress.log" if len(divided) > 10 else ""
        return f"longest part {longest}, divided: {'; '.join(divided[:10]) or 'none'}{more}"

    def space(self):
        """The gigabytes left for another part when the running ones get what they are expected to need."""
        if not self.running:
            return float("inf")
        free, growth = free_memory(), sum(max(p.room - p.used, 0) for p in self.running)
        left = self.memory - growth - sum(p.used for p in self.running)
        return left if free is None else min(left, free - growth - self.reserve)

    def fill(self):
        while self.waiting and len(self.running) < self.workers:
            space, now = self.space(), time.monotonic()
            part = next((p for p in self.waiting if min(p.room, self.part_memory) <= space), None)
            if part is self.waiting[0]:
                self.passed = None
            else:
                self.passed = self.passed or now
                if part is None or now - self.passed > PATIENCE:
                    return
            self.waiting.remove(part)
            self.start(part)
        if not self.waiting and self.workers - len(self.running) > 1:
            self.help(self.workers - len(self.running))

    def help(self, idle):
        """Run the functions of the part that has run longest again in smaller parts, on `idle` workers."""
        now = time.monotonic()
        long = [p for p in self.running if not p.children and not p.batch and not p.why and p.size() != 1 and
                now - p.started >= HELP_AFTER]
        if long:
            part = min(long, key=lambda p: p.started)
            self.log(part, "workers are idle" + DIVIDED)
            self.waiting += part.divide(min(part.size() or FEW, max(4, 2 * idle), FEW))

    def start(self, part):
        # Coalesce only sibling leaves. A speculative parent's result then
        # supersedes the whole batch together. Keep enough work for idle slots.
        selector = ["--shard", part.label] if part.count > 1 else []
        spare = len(self.waiting) - (self.workers - len(self.running) - 1)
        if self.batch_shards > 1 and part.parent and not (part.why or part.solo or part.children) and spare > 0:
            for other in part.parent.children:
                if other in self.waiting and not (other.why or other.solo or other.children):
                    self.waiting.remove(other)
                    part.batch.append(other)
                    if len(part.batch) >= min(spare, self.batch_shards - 1):
                        break
            if part.batch:
                selector = ["--shards", ",".join(p.label for p in [part, *part.batch])]
        hint = self.hints.get(part.module.name)
        plan = ["--plan", str(hint)] if hint else []
        command = [*self.certify, *self.options, *plan, *(LEAST if part.why else []), *selector, part.module.name]
        with open(self.path(part, ".tmp"), "wb") as out, open(self.path(part, ".err"), "wb") as err:
            part.process = subprocess.Popen(command, cwd=self.root, env=self.env, stdin=subprocess.DEVNULL, stdout=out,
                                            stderr=err, start_new_session=True, preexec_fn=with_parent)
        part.started, part.used, part.shared, part.peak = time.monotonic(), 0, 0, 0
        self.running.append(part)

    def ended(self, part, status, usage):
        """Forget the process of `part`. Returns its exit code, negative for a signal."""
        part.process.returncode = -os.WTERMSIG(status) if os.WIFSIGNALED(status) else os.WEXITSTATUS(status)
        code, part.process = part.process.returncode, None
        # The kernel knows the largest size, which can last for less time than a tick.
        largest = usage.ru_maxrss / (2 ** 30 if sys.platform == "darwin" else 2 ** 20)
        part.peak = max(part.peak, largest - part.shared)
        self.costs[part.module.name, part.label] = (usage.ru_utime + usage.ru_stime, part.peak)
        self.running.remove(part)
        return code

    def stop(self, part):
        try:
            os.killpg(part.process.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        _, status, usage = os.wait4(part.process.pid, 0)
        self.ended(part, status, usage)

    def watch(self):
        used, limits = used_memory([p.process.pid for p in self.running]), {}
        for part in list(self.running):
            part.used, part.shared = used.get(part.process.pid, (part.used, part.shared))
            part.peak = max(part.peak, part.used)
            pid, status, usage = os.wait4(part.process.pid, os.WNOHANG)
            if pid:
                self.ready[part] = self.ended(part, status, usage)
            elif part.used > self.part_memory:
                limits[part] = f"memory limit ({self.part_memory:.0f} GB)"
            elif time.monotonic() - part.started > self.wall:
                limits[part] = f"wall limit ({self.wall:.0f} s)"
        # All these processes read the files before this comparison, so it counts for each of their results.
        if (self.ready or limits) and self.files.changed():
            raise ValueError("the build changed while this ran, so the rest needs a new directory")
        while self.ready:
            part = next(iter(self.ready))
            self.take(part, self.ready.pop(part))
        for part, reason in limits.items():
            if part.process:  # else the result of another part has stopped it
                self.stop(part)
                self.stopped(part, reason)
        free = free_memory()
        short = sum(p.used for p in self.running) > self.memory or free is not None and free < self.reserve
        if short and len(self.running) > 1:
            part = max(self.running, key=lambda p: p.used - p.room)
            self.stop(part)
            self.log(part, "waits for room")
            part.room = min(max(1.5 * part.used, part.room), self.part_memory)
            if part.batch:
                self.retry_batch(part, "memory pressure")
            else:
                self.waiting.insert(0, part)

    def retry_batch(self, part, reason):
        """A batch failure gives no evidence that any one shard needs smaller limits."""
        self.log(part, "retry separately: " + reason)
        group = [part, *part.batch]
        part.batch = []
        for p in group:
            p.solo = True
        self.waiting[:0] = group

    def take_batch(self, part, code):
        """Accept only a successful, ordered stream. Publish via the ordinary
        shard checker. Charge shared costs and stderr once, to the first part."""
        if code:
            return self.retry_batch(part, f"exit {code}")
        group = [part, *part.batch]
        try:
            with self.path(part, ".tmp").open("rb") as stream:
                for p in group:
                    line = stream.readline()
                    report = json.loads(line)
                    if (report["module"], report["shard"]) != (p.module.name, p.label):
                        raise ValueError("unexpected shard")
                    if p is not part:
                        self.path(p, ".err").write_bytes(b"")
                        self.path(p, ".tmp").write_bytes(line)
                    else:
                        first = line
                if stream.read(1):
                    raise ValueError("extra output")
        except (KeyError, TypeError, ValueError):
            return self.retry_batch(part, "invalid shard stream")
        part.batch = []
        self.path(part, ".tmp").write_bytes(first)
        for p in group:
            self.take(p, 0)

    def take(self, part, code):
        """The result of a part that ended by itself."""
        if part.batch:
            return self.take_batch(part, code)
        errors = self.path(part, ".err").read_text(encoding="utf-8", errors="replace")
        try:
            report = json.loads(self.path(part, ".tmp").read_bytes())
            rows, certified = len(report["functions"]), report["certified"]
            complete = (code == 0 and
                        (report["module"], report.get("shard", "1/1")) == (part.module.name, part.label))
        except (ValueError, KeyError, TypeError):
            complete = False
        if not complete:
            said = " ".join([line for line in errors.splitlines() if line.strip()][-1:])[:300]
            if code != 2:
                return self.stopped(part, (f"signal {-code}" if code < 0 else f"exit code {code}") + f": {said}")
            if said.startswith("usage:"):
                raise ValueError(f"certify does not take these options: {' '.join(self.options)}")
            # certify refuses the module as a whole: no source file, or it does not elaborate.
            self.log(part, f"refused: {said}")
            return self.end(part.module, f"refused: {said}")
        if part.why and rows > 1:  # more functions than expected: only a single one gets the smaller limits
            self.log(part, "more than one function with the smaller limits")
            part.why = None
            self.path(part, ".why").unlink()
            self.waiting[:0] = part.divide(rows)
            return
        os.replace(self.path(part, ".tmp"), self.path(part, ".json"))
        part.result = DONE
        part.module.learn(report)
        skipped = sum(map(int, re.findall(r"^certify: .*, (\d+) not run$", errors, re.M)))
        self.log(part, DONE, (rows, certified), skipped)
        self.settle(part)

    def stopped(self, part, reason):
        """A part has no report: divide it, or give its only function the smaller limits, or record the reason."""
        if part.batch:
            return self.retry_batch(part, reason)
        module = part.module
        module.stops += 1
        size, hopeless = part.size(), module.stops >= GIVE_UP and not module.finished
        divide = not part.children and not hopeless and (size is None or size > 1)
        self.log(part, reason + (DIVIDED if divide else ""))
        if part.children:
            return self.settle(part)
        if divide:
            self.waiting[:0] = part.divide(size if size and size <= FEW else 8)
            return
        if hopeless:
            for other in [p for p in self.waiting if p.module is module]:
                self.waiting.remove(other)
                self.fail(other, f"not run, since {module.stops} parts of the module stopped and none finished: "
                                 f"{reason}")
        elif not part.why and LEAST[0] not in self.options:
            part.why = reason
            self.path(part, ".why").write_text(reason, encoding="utf-8")
            self.waiting.insert(0, part)
            return
        self.fail(part, f"{part.why}, then {reason}" if part.why else reason)
        self.settle(part)

    def fail(self, part, reason):
        part.result = reason
        self.path(part, ".failed").write_text(reason, encoding="utf-8")

    def drop(self, parts):
        for part in parts:
            if part.process or part in self.ready:
                if part.process:
                    self.stop(part)
                self.ready.pop(part, None)
                self.log(part, "not needed")
            if part in self.waiting:
                self.waiting.remove(part)

    def settle(self, part):
        """After a result of `part`: end what is not needed any more, and write the report of a finished module."""
        if part.result == DONE:
            self.drop(part.below())
            part.children = []
        above = part
        while above:
            if above.complete():
                self.drop([above])
            above = above.parent
        if part.module.root.over():
            self.end(part.module)

    def end(self, module, reason=None):
        """Write the report of a module, or the reason why there is none, and remove its parts."""
        leaves = [] if reason else module.root.leaves()
        done = [p for p in leaves if p.result == DONE]
        rest = [p for p in leaves if p.result != DONE]
        if done:
            try:
                report = self.report(module, done, rest)
            except (ValueError, KeyError) as error:
                reason = f"the reports of its parts do not fit together: {error}"
        elif reason is None:
            reason = rest[0].result
        if reason:
            self.drop([module.root, *module.root.below()])
        with open(self.out / f"{module.name}.err", "wb") as errors:
            for path in [self.path(p, ".err") for p in done] or sorted(self.parts.glob(module.name + ".shard-*.err")):
                errors.write(path.read_bytes())
        # The module is finished when its report or its reason is there. All else can be made again from them.
        if reason:
            replace(self.out / f"{module.name}.failed", reason + "\n")
            self.lost[module.name] = [(module.name, "all", reason)]
        else:
            if module.root in done and not module.root.why:  # as certify wrote it
                os.replace(self.path(module.root, ".json"), self.out / f"{module.name}.json")
            else:
                text = json.dumps(report, ensure_ascii=False, separators=(",", ":"))
                replace(self.out / f"{module.name}.json", text + "\n")
            costs = [self.costs.get((module.name, p.label), (0, 0)) for p in leaves]
            self.table[module.name] = (sum(c for c, _ in costs), max(g for _, g in costs), len(report["functions"]))
            if rest:
                self.lost[module.name] = [(module.name, p.label, p.result) for p in rest]
        self.write_missing()
        self.clean_parts({module.name})
        self.open.remove(module)

    def report(self, module, done, rest):
        """The report of a module from the parts `done`, with the reasons for the parts `rest` that have none."""
        smaller = []

        def load(part):
            report = json.loads(self.path(part, ".json").read_bytes())
            if part.why:
                smaller.extend(dict(name=row["name"], options=LEAST, reason=part.why)
                               for row in report["functions"])
            return report

        if module.root in done:
            report = load(module.root)
        else:
            report = join_shards.join(module.name, map(load, done), [p.label for p in rest])
        if smaller:
            report["smallerLimits"] = smaller
        if rest:
            report["missing"] = [dict(shard=p.label, reason=p.result) for p in rest]
        return report


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("directory", type=Path, help="for the reports")
    selection = parser.add_mutually_exclusive_group()
    selection.add_argument("--toolchain", action="store_true",
                           help="all installed Lean modules, including standalone tools")
    selection.add_argument("--library", choices=("Init", "Std", "Lean", "Lake"),
                           help="measure just this library, keeping the default Init and Std census separate")
    selection.add_argument("--modules", type=Path, help="one module name on each line (default: all of Init and Std)")
    parser.add_argument("--plans", type=Path, help="try the call graphs recorded in DIR/<Module>.json first")
    parser.add_argument("--times", type=Path, default=HERE / "census-times.tsv", help="the times of an earlier run")
    try:
        processors = len(os.sched_getaffinity(0))
    except AttributeError:
        processors = os.cpu_count() or 1
    parser.add_argument("--workers", type=int, default=max(1, processors // 2),
                        help="parts at the same time (default: half of the processors, here %(default)s)")
    parser.add_argument("--memory", type=float,
                        help="gigabytes for all parts together (default: 90%% of the free ones)")
    parser.add_argument("--batch-shards", type=int, default=1, choices=range(1, FEW + 1),
                        help="reuse one elaboration for up to this many sibling shards (default 1)")
    parser.add_argument("--part-memory", type=float, default=34,
                        help="most gigabytes for one part (default %(default)s)")
    parser.add_argument("--part-seconds", type=float, default=600,
                        help="a longer module runs in parts (default %(default)s)")
    parser.add_argument("--wall", type=float, default=3600, help="most seconds for one part (default %(default)s)")
    parser.add_argument("--root", type=Path, default=HERE.parent,
                        help="the repository with the build (default: this one)")
    parser.add_argument("options", nargs="*", help="after --: further options for certify")
    args = parser.parse_args()
    certify = args.root.resolve() / ".lake/build/bin/certify"
    if not certify.exists():
        parser.error(f"{certify} does not exist: run `lake build CertiLean CertiLeanCertify certify` first")
    signal.signal(signal.SIGTERM, signal.default_int_handler)
    try:
        env = environment(args.root)
        if args.modules:
            names = args.modules.read_text(encoding="utf-8").split()
        elif args.toolchain:
            names = toolchain_modules(env, None)
        elif args.library:
            names = toolchain_modules(env, [args.library])
        else:
            names = toolchain_modules(env)
        names = list(dict.fromkeys(names))
        census = Census(args.directory, names, read_times(args.times), [str(certify)], args.options, args.root, env,
                        args.workers, args.memory, args.part_memory, args.part_seconds, args.wall,
                        batch_shards=args.batch_shards, plans=args.plans)
        hours = sum(m.seconds or 0 for m in census.open) / 3600
        print(f"{len(census.open)} of {len(names)} modules in {len(census.waiting)} parts, {hours:.1f} hours of one "
              f"processor by the table, {args.workers} at a time, {census.memory:.0f} GB", flush=True)
        started = time.monotonic()
        lost = census.run()
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        parser.error(str(error))
    except KeyboardInterrupt:
        sys.exit("stopped: the same command goes on with what is left")
    reports = sum((census.out / f"{name}.json").exists() for name in names)
    for line in census.lines("missing.tsv"):
        print("no report: " + line.replace("\t", " "))
    print(f"{reports} reports of {len(names)} modules in {(time.monotonic() - started) / 3600:.2f} hours, "
          f"{census.summary()}")
    sys.exit(1 if lost else 0)


if __name__ == "__main__":
    main()
