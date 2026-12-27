#!/usr/bin/env python3
"""Measure `certified_decide` and `decide +kernel` against `native_decide` on real uses.

The public goals are the uses of `native_decide` in the source files listed in sources.json (cloned
into CORPUS_DIR at the recorded commits, and only read there). Each use is replaced in place by `audit_decide N`
(CertiLeanAudit.lean), so that every method meets the goal that `native_decide` met in its file. The
controls are the goals of ../corpus.json, each in a file of its own.

    python3 run.py build               # compile CertiLeanAudit and the local modules of each project
    python3 run.py scan [--only P ...] # one Lean process per file: the goals native_decide proves
    python3 run.py measure METHOD ...  # one Lean process per goal; writes the results file of each method
    python3 run.py report              # results.md, from the results files
    python3 run.py check               # every goal is measured, the controls end as expected, README.md has the numbers
    python3 run.py lost DIR            # the goals proved in the results files of DIR and not in the ones here
    python3 run.py code                # the hash of the code that the rows of `certified_decide` name

The results files and results.md are in this directory, or in the one that `--out` names.

`scan` runs each file with every use measured by `native_decide`; a goal enters corpus.json when
`native_decide` proves it there on Lean 4.37.0. The others are under `dropped` with the message of their run; one of
them has a universe parameter, which the wrapper does not take. goals.json lists the public goals that `measure` runs
and the memory cap of the large ones. METHOD is one of METHODS. A run that a results file has already is
kept, unless `--force`. A run is stopped when the goal has used CAP s of CPU time, or WALL_CAP s of wall
clock, since it started, and repeated with LARGE_MEMORY when it reached MEMORY. The options are those of the
goal's source file, and Lean's defaults for a control.

The measured code is that of the checkout at AUDIT_ROOT (default: the checkout of this file), which
must be built. The runner reads it only, when AUDIT_BUILD names another place for the compiled wrapper:

    AUDIT_ROOT=CHECKOUT AUDIT_BUILD=DIR python3 run.py build --only none   # CertiLeanAudit only
    AUDIT_ROOT=CHECKOUT AUDIT_BUILD=DIR python3 run.py measure fast --goals new

Two more methods have a section of their own in the report. `async` is `certified_decide` with `Elab.async` on, as
Lean's command line has it. `observed` is `certified_decide +native`: it needs `packages/Asm` built
under AUDIT_ROOT, and is measured on the first goals of the order only:

    python3 run.py measure async --goals old new rest
    python3 run.py measure observed --goals old --first 43

With --plain the scheduler limits memory (one goal per 36 GB job). The runner samples CPU and
RSS from /proc and skips systemd, launch waits and shared slots. Otherwise:

Every runner on the box takes one of MEASURE_SLOTS slots (file locks) for each goal it measures.
Every Lean process runs at nice 19, in a systemd scope with a memory cap, and is launched only when
`free -g` gives at least 400 GB available and `mpstat 5 1` gives the box at most 85% busy.
"""

import argparse
import collections
import concurrent.futures
import contextlib
import fcntl
import functools
import hashlib
import json
import os
import pathlib
import random
import re
import shutil
import signal
import subprocess
import sys
import tempfile
import threading
import time

HERE = pathlib.Path(__file__).resolve().parent
ROOT = pathlib.Path(os.environ.get("AUDIT_ROOT") or HERE.parent.parent.parent).resolve()
ASM = ROOT / "packages/Asm"
sys.path.insert(0, str(HERE))
from lex import occurrences, without_comments  # noqa: E402
from proc_usage import cpu_model, sample  # noqa: E402

CORPUS_DIR = pathlib.Path(os.environ.get("CORPUS_DIR", pathlib.Path.home() / ".cache/certilean-decide-corpus"))
BUILD = CORPUS_DIR / "build"
SOURCES = HERE / "sources.json"
CORPUS = HERE / "corpus.json"
CONTROLS = HERE.parent / "corpus.json"
TABLE = "results.md"
README = HERE.parent.parent.parent / "README.md"
SCANS = CORPUS_DIR / "scans"
LOGS = CORPUS_DIR / "logs"
ELAN = pathlib.Path(os.environ.get("ELAN_HOME", pathlib.Path.home() / ".elan"))
TOOLCHAIN = ELAN / "toolchains/leanprover--lean4---v4.37.0"
LEAN = TOOLCHAIN / "bin/lean"
MATHLIB = CORPUS_DIR / "mathlib4/.lake"
GOALS = HERE / "goals.json"
WRAPPER = HERE / "CertiLeanAudit.lean"
# CertiLeanAudit.olean, compiled against ROOT's CertiLean; elsewhere when ROOT is read only.
AUDIT_BUILD = pathlib.Path(os.environ.get("AUDIT_BUILD") or ROOT / ".lake/build/audit").resolve()
PLAIN = False
MEASURE_SLOTS = 4  # goals measured at once, over every runner
CAP = 600  # CPU seconds for the goal
WALL_CAP = 2400  # wall-clock seconds for the goal
BUILD_JOBS = 3  # the CPU quota is shared with the measurements
BUILD_SLOTS = threading.Semaphore(BUILD_JOBS)  # compiles at once, over all projects
MEMORY = "16G"  # memory cap of a measurement's scope, unless goals.json gives the goal its own
LARGE_MEMORY = "36G"  # the cap of the second run of a goal that the first cap stopped
BACKGROUND_WEIGHT = 25  # CPU weight of the scope of a scan or a build; a measurement's has the default
NICE = 19  # of every Lean process
MIN_AVAILABLE_GB = 400  # a Lean process is launched only with this much memory available (`free -g`)
SLICE = [f"--slice={os.environ['AUDIT_SLICE']}"] if os.environ.get("AUDIT_SLICE") else []  # a systemd slice for all runs
MAX_BUSY = 0.85  # and the box at most this busy (`mpstat 5 1`)
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
GROUPS = ("old", "new", "rest")  # the groups of public goals in goals.json, in the measurement order
SYSTEMD = {"XDG_RUNTIME_DIR": "/run/user/1000",
           "DBUS_SESSION_BUS_ADDRESS": "unix:path=/run/user/1000/bus"}  # the user's systemd
LARGE = threading.Semaphore(1)  # one goal at a time with a memory cap of its own


def lean_path(project=None):
    roots = [d / ".lake/build/lib/lean" for d in (ROOT, ASM, ASM / "deps/compcert4lean")]
    roots.append(MATHLIB / "build/lib/lean")
    roots += sorted(p / ".lake/build/lib/lean" for p in (MATHLIB / "packages").iterdir())
    roots.append(AUDIT_BUILD)
    if project:
        roots.append(BUILD / project)
    return ":".join(map(str, roots))


def module_path(module, suffix):
    """The relative path of a module's file: `A.«2d»` is A/2d."""
    return pathlib.Path(*(c.strip("«»") for c in module.split("."))).with_suffix(suffix)


def module_exists(module, project=None):
    rel = module_path(module, ".olean")
    dirs = [TOOLCHAIN / "lib/lean"] + [pathlib.Path(d) for d in lean_path(project).split(":")]
    return any((d / rel).exists() for d in dirs)


# The header of a Lean file: comments, `module`, `prelude` and imports.
HEADER_TOKEN = re.compile(
    r"\s+|--[^\n]*|/-(?!-)[\s\S]*?-/|module\b|prelude\b|(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?[\w.«»']+")


def split_header(src):
    """(imports, offset of the body, has prelude) of a Lean file."""
    pos, imports, prelude = 0, [], False
    while True:
        m = HEADER_TOKEN.match(src, pos)
        if not m or m.end() == pos:
            break
        tok = m.group(0)
        if tok.startswith("prelude"):
            prelude = True
        elif "import" in tok and not tok.startswith(("--", "/-")):
            imports.append(tok.split()[-1])
        pos = m.end()
    return imports, pos, prelude


def adapt_imports(imports, project, local):
    """The imports of a file on Lean 4.37.0, or the reason there is none: a module that moved
    becomes its library root (`Mathlib.X` becomes `Mathlib`), a local module is built here."""
    out = []
    for m in imports:
        root = m.split(".")[0]
        if m in local or module_exists(m, project):
            out.append(m)
        elif root in ("Mathlib", "Batteries", "Aesop", "Plausible", "Qq"):
            out.append(root)
        elif root == "Std" and module_exists("Batteries." + m[4:]):
            out.append("Batteries." + m[4:])  # Std4 was renamed Batteries
        else:
            return None, f"import {m} is not available"
    return list(dict.fromkeys(out)), None


def transform(src, imports):
    """The source with each use replaced by `audit_decide N`, after `imports`."""
    _, body, _ = split_header(src)
    occs = occurrences(src)
    out, last = [], body
    for n, (s, e) in enumerate(occ for occ in occs if occ[0] >= body):
        out.append(src[last:s])
        out.append(f"audit_decide {n}")
        last = e
    out.append(src[last:])
    return "".join(f"import {m}\n" for m in imports) + "".join(out)


def wrapper_modules(method=None):
    """What a measured file imports first: the wrapper, and the module that `certified_decide +native` needs."""
    return ["CertiLeanAudit", *(["CertiLeanAsm.Native"] if method == "observed" else [])]


INCLUDE = re.compile(r'include_str\s*"([^"]+)"')


def stage_includes(src, origin, dest):
    """Copy the files that `include_str` reads in `src`, the source of the file `origin`, to the
    directory `dest` of its copy, at the same relative paths. A file that the sparse checkout
    left out is read from HEAD of the clone."""
    for rel in INCLUDE.findall(src):
        source = (origin.parent / rel).resolve()
        target = dest / rel
        target.parent.mkdir(parents=True, exist_ok=True)
        if source.is_file():
            shutil.copyfile(source, target)
            continue
        top = subprocess.run(["git", "-C", str(origin.parent), "rev-parse", "--show-toplevel"],
                             capture_output=True, text=True).stdout.strip()
        if top:
            blob = subprocess.run(["git", "-C", top, "show", f"HEAD:{os.path.relpath(source, top)}"],
                                  capture_output=True, timeout=600)
            if blob.returncode == 0:
                target.write_bytes(blob.stdout)


def positions(src):
    """(line, column) of each use in the body, numbered as in `transform`."""
    _, body, _ = split_header(src)
    res = []
    for s, _ in occurrences(src):
        if s >= body:
            line = src.count("\n", 0, s) + 1
            res.append((line, s - (src.rfind("\n", 0, s) + 1)))
    return res


def available_gb():
    """The memory available, in GB, as `free -g` gives it."""
    out = subprocess.run(["free", "-g"], capture_output=True, text=True).stdout
    row = next((l.split() for l in out.splitlines() if l.startswith("Mem:")), None)
    if row is None:
        sys.exit(f"free -g gives no memory row: {out!r}")
    return int(row[6])


def busy():
    """The busy share of the box's CPUs over 5 s, as `mpstat 5 1` gives it (100% less %idle)."""
    out = subprocess.run(["mpstat", "5", "1"], capture_output=True, text=True).stdout
    row = next((l.split() for l in out.splitlines() if l.split()[:2] == ["Average:", "all"]), None)
    if row is None:
        sys.exit(f"mpstat 5 1 gives no average: {out!r}")
    return 1 - float(row[-1]) / 100


LIVE = set()  # the running Lean process groups, stopped with the driver


def stop_live(signum, frame):
    for proc in list(LIVE):
        try:
            os.killpg(proc.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
    os._exit(1)


def wait_for_room():
    """Return when `free -g` gives at least MIN_AVAILABLE_GB available and `mpstat 5 1` gives the
    box at most MAX_BUSY busy; checked before each launch of a Lean process."""
    if PLAIN:
        return
    while available_gb() < MIN_AVAILABLE_GB or busy() > MAX_BUSY:
        time.sleep(1)


def scope_file(pid, name):
    """The text of the file `name` of the cgroup of the systemd scope of `pid`, or None."""
    try:
        cgroup = pathlib.Path(f"/proc/{pid}/cgroup").read_text().strip().split("::", 1)[1]
        return pathlib.Path(f"/sys/fs/cgroup{cgroup}/{name}").read_text()
    except (OSError, IndexError):
        return None


def scope_cpu(pid):
    """The CPU seconds used so far by the processes of the systemd scope of `pid`, or None."""
    m = re.search(r"usage_usec (\d+)", scope_file(pid, "cpu.stat") or "")
    return int(m.group(1)) / 1e6 if m else None


def scope_memory(pid):
    """The peak memory of the systemd scope of `pid` so far, in MB, or None."""
    peak = (scope_file(pid, "memory.peak") or "").strip()
    return int(peak) // 2**20 if peak.isdigit() else None


def scope_result(unit):
    """How the systemd scope `unit` ended: "success", "oom-kill" (a process killed by the kernel's
    OOM killer at the scope's memory cap, after which systemd stops the scope), ... A failed scope
    stays loaded until it is reset, which this does."""
    def show():
        out = subprocess.run(["systemctl", "--user", "show", unit, "-p", "ActiveState",
                              "-p", "Result"], capture_output=True, text=True,
                             env=dict(os.environ, **SYSTEMD)).stdout
        return dict(l.split("=", 1) for l in out.splitlines() if "=" in l)
    state = show()
    for _ in range(20):  # systemd sees that the scope is empty shortly after its last process ends
        if state.get("ActiveState") not in ("active", "deactivating"):
            break
        time.sleep(0.5)
        state = show()
    if state.get("ActiveState") == "failed":
        subprocess.run(["systemctl", "--user", "reset-failed", unit], capture_output=True,
                       env=dict(os.environ, **SYSTEMD))
    return state.get("Result")


def lean_run(lean_file, env_extra, project, memory, events, cap=CAP, before_start=1800, log=None,
             background=False, elab_async=False):
    """Run Lean on `lean_file` in a systemd scope, at nice NICE; stop it when it has used `cap` s of
    CPU time after the target starts (an `event: start` line in `events`), or WALL_CAP s of wall
    clock after the start, or `before_start` s after launch without a start. The cap is on CPU time
    since the box's CPU quota is shared: a run gets a share of a core that depends on the other jobs.
    A measurement's scope has the default CPU weight (100); a `background` run's (a scan) has
    BACKGROUND_WEIGHT, so that it takes little CPU from measurements running at the same time.
    `elab_async` is the option `Elab.async`.
    Returns (rc, output, seconds, peak RSS in MB, stopped: None, "cpu", "wall" or "memory", CPU
    seconds of the scope after the start). "memory": the kernel killed Lean at the memory cap; the
    peak is then that of the scope (polled each second), since /usr/bin/time is stopped with it."""
    wait_for_room()
    stats = pathlib.Path(str(events) + ".time")
    stats.unlink(missing_ok=True)
    option = f"-DElab.async={str(elab_async).lower()}"
    inner = (f"prlimit --pid $$ --core=1:1; export LEAN_NUM_THREADS=6; exec nice -n {NICE} "
             f"/usr/bin/time -o {stats} -f '%M %e' {LEAN} {option} {lean_file}")
    env = dict(os.environ, LEAN_PATH=lean_path(project), AUDIT_OUT=str(events), **env_extra,
               **SYSTEMD)
    unit = f"nb-{os.getpid()}-{threading.get_ident()}-{time.time_ns()}.scope"
    weight = ["-p", f"CPUWeight={BACKGROUND_WEIGHT}"] if background else []
    cmd = ["systemd-run", "--user", "--scope", "-q", f"--unit={unit}", *SLICE,
           *weight, "-p", f"MemoryMax={memory}", "-p", "MemorySwapMax=0", "bash", "-c", inner]
    if PLAIN:
        cmd = ["bash", "-c", 'exec nice "$@"', "lean", "-n", str(NICE), str(LEAN),
               option, str(lean_file)]
    out = open(log or os.devnull, "w")
    proc = subprocess.Popen(cmd, stdout=out, stderr=subprocess.STDOUT, env=env,
                            start_new_session=True, cwd=lean_file.parent)
    LIVE.add(proc)
    launched, started, stopped = time.time(), None, None
    cpu_start = cpu = peak = None
    while proc.poll() is None:
        time.sleep(0.2 if PLAIN else 1)
        if proc.poll() is not None:
            break
        now = time.time()
        current, rss = sample(proc.pid) if PLAIN else (scope_cpu(proc.pid), scope_memory(proc.pid))
        peak = max(peak or 0, rss or 0) or peak
        if started is None and events.exists() and '"event":"start"' in events.read_text():
            started, cpu_start = now, current
        if started and cpu_start is not None and current is not None:
            cpu = current - cpu_start
        if started and cpu is not None and cpu > cap:
            stopped = "cpu"
        elif started and now - started > (WALL_CAP if cpu_start is not None else cap):
            stopped = "wall"
        elif not started and now - launched > before_start:
            stopped = "wall"
        if stopped:
            os.killpg(proc.pid, signal.SIGKILL)
            proc.wait()
    LIVE.discard(proc)
    out.close()
    rss = seconds = None
    if stats.exists() and stats.read_text().split():
        r, s = stats.read_text().split()[-2:]
        rss, seconds = int(r) // 1024, float(s)
    if PLAIN:
        rss = peak
    elif scope_result(unit) == "oom-kill" and not stopped:
        stopped, rss = "memory", rss or peak
    output = pathlib.Path(log).read_text(errors="replace") if log else ""
    return proc.returncode, output, seconds or time.time() - launched, rss, stopped, cpu


def jsonl(path):
    """The JSON lines of `path` (split at newlines only: statements may contain U+2028)."""
    if not path.exists():
        return []
    return [json.loads(l) for l in path.read_text().split("\n") if l.strip()]


def load(path, default):
    return json.loads(path.read_text()) if path.exists() else default


def save(path, data):
    tmp = path.with_suffix(".tmp")
    tmp.write_text(json.dumps(data, indent=1, ensure_ascii=False) + "\n")
    tmp.replace(path)


def local_modules(project):
    """The local modules of the project: module name -> path."""
    base = CORPUS_DIR / project["dir"]
    if "modules" in project:
        return {m: CORPUS_DIR / p for m, p in project["modules"].items()}
    mods = {}
    for r in project.get("src_roots", ["."]):
        for p in (base / r).rglob("*.lean"):
            if ".lake" in p.parts or "lakefile" in p.name:
                continue
            mods[".".join(p.relative_to(base / r).with_suffix("").parts)] = p
    return mods


def build_command(cmd, **kwargs):
    """Drop the scope prefix when the scheduler limits the whole job."""
    return subprocess.run(cmd[cmd.index("bash"):] if PLAIN else cmd, **kwargs)


def build_project(project):
    """Compile the local modules that the listed files import, in dependency order, into
    BUILD/<name>. A module that does not compile is recorded; files importing it are skipped."""
    out_dir = BUILD / project["name"]
    out_dir.mkdir(parents=True, exist_ok=True)
    mods = local_modules(project)
    status = load(out_dir / "status.json", {})
    order, seen = [], set()

    def visit(m, stack=()):
        if m in seen or m not in mods or m in stack:
            return
        imports, _, _ = split_header(mods[m].read_text(errors="replace"))
        for i in imports:
            visit(i, stack + (m,))
        seen.add(m)
        order.append(m)

    for f in project["files"]:
        imports, _, _ = split_header((CORPUS_DIR / project["dir"] / f).read_text(errors="replace"))
        for i in imports:
            visit(i)
    lock = threading.Lock()

    def compile_one(m):
        src = mods[m].read_text(errors="replace")
        imports, body, _ = split_header(src)
        if any(status.get(i) not in (None, "ok") for i in imports if i in mods):
            result = "a local import failed"
        else:
            adapted, why = adapt_imports(imports, project["name"], mods)
            if adapted is None:
                result = why
            else:
                target = out_dir / module_path(m, ".olean")
                target.parent.mkdir(parents=True, exist_ok=True)
                with tempfile.TemporaryDirectory(prefix="nb-") as tmp:
                    # Lean names the module after the path of the file below the working directory.
                    f = pathlib.Path(tmp) / module_path(m, ".lean")
                    f.parent.mkdir(parents=True, exist_ok=True)
                    f.write_text("".join(f"import {i}\n" for i in adapted) + src[body:])
                    stage_includes(src, mods[m], f.parent)
                    with BUILD_SLOTS:
                        wait_for_room()
                        env = dict(os.environ, LEAN_PATH=lean_path(project["name"]), **SYSTEMD)
                        r = build_command(["systemd-run", "--user", "--scope", "-q",
                                            *SLICE, "-p",
                                            f"CPUWeight={BACKGROUND_WEIGHT}",
                                            "-p", "MemoryMax=16G", "-p",
                                            "MemorySwapMax=0", "bash", "-c",
                                            f"prlimit --pid $$ --core=1:1; export LEAN_NUM_THREADS=6; exec nice -n {NICE} timeout 1800 {LEAN} "
                                            f"-o {target} {f}"], capture_output=True, text=True, env=env,
                                           cwd=tmp)
                errs = [l.replace(f"{tmp}/", "") for l in (r.stdout + r.stderr).splitlines()
                        if ": error" in l]
                result = "ok" if r.returncode == 0 else \
                    "does not compile within 1800 s" if r.returncode == 124 else \
                    f"does not compile: {(errs or ['rc %d' % r.returncode])[0][:300]}"
        with lock:
            status[m] = result
            save(out_dir / "status.json", status)
        print(f"{project['name']}: {m}: {result}", flush=True)

    # A module is compiled once its local imports are; `order` is topological, so the earliest
    # waiting task always has its imports done. BUILD_SLOTS bounds the compiles of all projects.
    done = {m: threading.Event() for m in order}

    def task(m):
        imports, _, _ = split_header(mods[m].read_text(errors="replace"))
        for i in imports:
            if i in done:
                done[i].wait()
        if m not in status:
            compile_one(m)
        done[m].set()

    with concurrent.futures.ThreadPoolExecutor(max_workers=2 * BUILD_JOBS) as pool:
        list(pool.map(task, order))
    return status


def cmd_build(args):
    AUDIT_BUILD.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ, LEAN_PATH=lean_path(), **SYSTEMD)
    olean = AUDIT_BUILD / "CertiLeanAudit.olean"
    # A running measurement loads the olean: it is only rewritten when the wrapper changed.
    if not olean.exists() or olean.stat().st_mtime < WRAPPER.stat().st_mtime:
        wait_for_room()
        r = build_command(["systemd-run", "--user", "--scope", "-q", *SLICE,
                            "-p", "MemoryMax=16G", "-p", "MemorySwapMax=0", "bash", "-c",
                            f"prlimit --pid $$ --core=1:1; export LEAN_NUM_THREADS=6; exec nice -n {NICE} "
                            f"{LEAN} -o {olean} {WRAPPER}"], cwd=HERE, env=env)
        if r.returncode:
            sys.exit("CertiLeanAudit does not compile")
    projects = [p for p in load(SOURCES, {})["projects"]
                if p.get("modules") and (not args.only or p["name"] in args.only)]
    with concurrent.futures.ThreadPoolExecutor(max_workers=len(projects) or 1) as pool:
        list(pool.map(build_project, projects))


def goal_id(project, file, occ, k):
    return f"{project}/{file}#{occ}.{k}"


def goals_met(p, file, src, lines):
    """The goals of a file of the project `p` that `native_decide` proved in a scan, and the others with its
    message, from the wrapper's lines."""
    pos, goals, dropped = positions(src), [], []
    for l in lines:
        line, col = pos[l["occ"]] if l["occ"] < len(pos) else (None, None)
        goal = {"id": goal_id(p["name"], file, l["occ"], l["k"]), "project": p["name"],
                "repo": p["repo"], "commit": p["commit"], "file": file, "line": line,
                "column": col, "occ": l["occ"], "k": l["k"], "statement": l["statement"]}
        if l["outcome"] == "proved":
            goals.append(dict(goal, native_scan_ms=l["ms"]))
        else:
            dropped.append(dict(goal, message=re.sub(r"\s+", " ", l.get("message") or "")[-300:]))
    return goals, dropped


def cmd_scan(args):
    sources = load(SOURCES, {})
    corpus = load(CORPUS, {"goals": [], "dropped": [], "files": []})
    done_files = {(f["project"], f["file"]) for f in corpus["files"]}
    for p in sources["projects"]:
        if args.only and p["name"] not in args.only:
            continue
        mods = local_modules(p)
        status = load(BUILD / p["name"] / "status.json", {})
        for file in p["files"]:
            if (p["name"], file) in done_files:
                continue
            src = (CORPUS_DIR / p["dir"] / file).read_text(errors="replace")
            imports, _, prelude = split_header(src)
            pos = positions(src)
            record = {"project": p["name"], "file": file, "uses": len(pos)}
            adapted, why = adapt_imports(imports, p["name"], mods)
            bad = [i for i in imports if i in mods and status.get(i) != "ok"]
            if prelude:
                why = "a prelude file"
            elif bad:
                why = f"local import {bad[0]}: {status.get(bad[0], 'not built')}"
            if adapted is None or why:
                record.update(outcome="skipped", reason=why)
            else:
                record["imports"] = adapted
                SCANS.mkdir(parents=True, exist_ok=True)
                stem = re.sub(r"[^\w.-]", "_", f"{p['name']}__{file}")
                events = SCANS / f"{stem}.jsonl"
                events.unlink(missing_ok=True)
                with tempfile.TemporaryDirectory(prefix="nb-") as tmp:
                    f = pathlib.Path(tmp) / "Goal.lean"
                    f.write_text(transform(src, wrapper_modules() + adapted))
                    stage_includes(src, CORPUS_DIR / p["dir"] / file, f.parent)
                    rc, output, seconds, rss, stopped, _ = lean_run(
                        f, {"AUDIT_TARGET": "all", "AUDIT_METHOD": "native"}, p["name"], "24G",
                        events, before_start=1800, log=str(events) + ".log", background=True)
                lines = jsonl(events)
                record.update(outcome="scanned", seconds=seconds, peak_rss_mb=rss, stopped=stopped,
                              invocations=len(lines),
                              proved=sum(l["outcome"] == "proved" for l in lines))
                failed = [l.get("message") or "" for l in lines if l["outcome"] != "proved"]
                first_error = re.search(r"error: (.*)", output)
                record["first_error"] = (failed[0][:300] if failed else
                                         first_error.group(1)[:300] if first_error else None)
                goals, dropped = goals_met(p, file, src, lines)
                corpus["goals"] += goals
                corpus["dropped"] += dropped
            corpus["files"].append(record)
            print(f"scan {p['name']}/{file}: {record['outcome']} "
                  f"{record.get('proved', '')}/{record['uses']} {record.get('reason') or ''}", flush=True)
            save(CORPUS, corpus)


# The methods: what the wrapper calls each, its results file and the tactic.
METHODS = {
    "native": ("results-native-decide.json", "native_decide"),
    "kernel": ("results-kernel.json", "decide +kernel"),
    "certified": ("results-default.json", "certified_decide"),
    "fast": ("results-fast.json", "certified_decide +fast"),
    "c": ("results-c.json", "certified_decide (share := 0)"),
}
# Runs with a section of their own in the report: `certified_decide` with `Elab.async` on, which the other runs turn
# off, and `certified_decide +native`, which runs an executable.
OTHERS = {
    "async": ("results-async.json", "certified_decide"),
    "observed": ("results-native.json", "certified_decide +native"),
}
# Tactics of Lean itself. Their results do not depend on this repository, so their rows name no code of it.
LEANS = ("native", "kernel")


@functools.lru_cache(None)
def module_code(path):
    """A module without comments, and the modules of this repository that it imports, with their files."""
    src = path.read_text()
    files = ((m, root / module_path(m, ".lean")) for m in split_header(src)[0] for root in (ROOT, ASM))
    return "\n".join(without_comments(src)), [(m, f) for m, f in files if f.exists()]


def code_of(method):
    """The code of `certified_decide`, or with `observed` of `certified_decide +native`, by module: the module of the
    tactic and what it imports from this repository, without comments."""
    module, folder = ("CertiLeanAsm.Native", ASM) if method == "observed" else ("CertiLean.Tactic.Decide", ROOT)
    todo, out = [(module, folder / module_path(module, ".lean"))], {}
    while todo:
        module, path = todo.pop()
        if module not in out:
            out[module], imports = module_code(path)
            todo += imports
    return out


def code_hash(method):
    """A hash of `code_of`. Unlike the name of a commit, it is the same in every checkout with this code."""
    text = "".join(f"{module}\n{code}\n" for module, code in sorted(code_of(method).items()))
    return hashlib.sha256(text.encode()).hexdigest()[:16]


def foreign_axioms(row):
    """Require the precise extra axiom checked by the measuring tactic for each native method."""
    extra = sorted(set(row["axioms"]) - ALLOWED)
    method = row["method"]
    if method not in ("native", "observed"):
        return extra
    if not extra:
        return ["missing native axiom"]
    if len(extra) != 1 or extra != row.get("declared") or row.get("checked") is not True:
        return extra
    if method == "native":
        own = re.search(r"(?:^|\.)_native\.native_decide\.ax_[0-9]+$", extra[0])
    else:
        own = extra[0].endswith(".native.observed")
    return [] if own else extra


@contextlib.contextmanager
def measure_slot():
    """Hold one of the MEASURE_SLOTS measurement slots, shared by every runner on the box through
    file locks, so that at most that many goals are measured at once. Runners wait for a slot in
    turn (the queue lock), so that one that frees a slot does not take it again ahead of another
    that is waiting."""
    if PLAIN:
        yield
        return
    locks = CORPUS_DIR / "meta"
    locks.mkdir(parents=True, exist_ok=True)
    with open(locks / "measure-queue.lock", "w") as queue:
        fcntl.flock(queue, fcntl.LOCK_EX)
        slot = None
        while slot is None:
            for i in range(MEASURE_SLOTS):
                fd = open(locks / f"measure-slot-{i}.lock", "w")
                try:
                    fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
                except BlockingIOError:
                    fd.close()
                    continue
                slot = fd
                break
            else:
                time.sleep(0.5)
        fcntl.flock(queue, fcntl.LOCK_UN)
    try:
        yield
    finally:
        fcntl.flock(slot, fcntl.LOCK_UN)
        slot.close()


def control_goals():
    """The goals of CONTROLS, with what the file of each needs besides the wrapper."""
    corpus = load(CONTROLS, {})
    goals = []
    for g in corpus["goals"]:
        goals.append(dict(g, id=f"controls/{g['id']}", project="controls", occ=0, k=0,
                          imports=corpus["imports"].get(g["file"], []),
                          text=f"\n{corpus['preambles'].get(g['file'], '')}\n"
                               f"theorem auditGoal : {g['statement']} := by audit_decide 0\n"))
    return goals


def project_of(goal):
    """The project whose modules the file of a goal can import, or None for a control."""
    return None if "text" in goal else goal["project"]


def goal_file(goal, directory, method):
    """Write the file of a goal for `method` to `directory`, with the files it reads, and return its path. A
    control is the only theorem of its file."""
    f, first = directory / "Goal.lean", wrapper_modules(method)
    if "text" in goal:
        f.write_text("".join(f"import {m}\n" for m in first + goal["imports"]) + goal["text"])
        return f
    p = next(p for p in load(SOURCES, {})["projects"] if p["name"] == goal["project"])
    origin = CORPUS_DIR / p["dir"] / goal["file"]
    src = origin.read_text(errors="replace")
    imports = next(x["imports"] for x in load(CORPUS, {})["files"]
                   if x["project"] == goal["project"] and x["file"] == goal["file"])
    f.write_text(transform(src, first + imports))
    stage_includes(src, origin, directory)
    return f


def run_goal(goal, method, cap=None):
    """Measure one goal; `cap` is its memory cap when that is not MEMORY."""
    LOGS.mkdir(parents=True, exist_ok=True)
    # The wrapper's JSON lines; the log and the output of /usr/bin/time go next to them.
    events = LOGS / (re.sub(r"[^\w.-]", "_", f"{goal['id']}__{method}") + ".jsonl")
    events.unlink(missing_ok=True)
    with (LARGE if cap else contextlib.nullcontext()), measure_slot(), \
            tempfile.TemporaryDirectory(prefix="nb-") as tmp:
        f = goal_file(goal, pathlib.Path(tmp), method)
        env = {"AUDIT_TARGET": f"{goal['occ']}:{goal['k']}",
               "AUDIT_METHOD": "certified" if method == "async" else method}
        load_at_start = round(os.getloadavg()[0], 1)
        rc, output, seconds, rss, stopped, cpu = lean_run(f, env, project_of(goal), cap or MEMORY, events,
                                                          log=str(events) + ".log", elab_async=method == "async")
    lines = jsonl(events)
    done = next((l for l in lines if l.get("event") == "done"), None)
    start = next((l for l in lines if l.get("event") == "start"), None)
    started = start is not None
    r = {"id": goal["id"], "method": method, "process_seconds": seconds,
         "peak_rss_mb": rss, "memory_cap": cap or MEMORY, "load": load_at_start,
         "goal_cpu_seconds": round(cpu, 2) if cpu is not None else None,
         "heartbeats_before": start.get("heartbeats_before") if start else None}
    if done:
        r.update(outcome=done["outcome"], ms=done["ms"], us=done.get("us"), route=done.get("route"),
                 axioms=done.get("axioms"), message=done.get("message"),
                 tactic_ms=done.get("tactic_ms"), kernel_ms=done.get("kernel_ms"),
                 cpu_ms=done.get("cpu_ms"), thread_cpu_us=done.get("thread_cpu_us"))
        if done.get("checked") is True:
            r["checked"] = True
        if done.get("declared"):
            r["declared"] = done["declared"]
        if r["outcome"] == "proved" and (not r.get("checked") or foreign_axioms(r)):
            r.update(outcome="failed", message=f"axioms {r['axioms']}")
    elif stopped == "memory":
        r.update(outcome="memory", stopped=stopped, message=memory_message(rss, started, cap or MEMORY))
    elif stopped and started:
        r.update(outcome="timeout", stopped=stopped,
                 message=f"no result within {CAP} s of CPU time" if stopped == "cpu" else
                 f"no result within {WALL_CAP} s of wall clock ({cpu or 0:.0f} s of CPU time)")
    else:
        crash = re.search(r"(Stack overflow[^\n]*|PANIC[^\n]*|error: [^\n]*)", output)
        why = crash.group(1) if crash else f"exit status {rc}"
        if not started:
            why = "the goal was not reached: " + why
        r.update(outcome="crashed", message=why[:500])
    print(f"{goal['id']} {method}: {r['outcome']} "
          f"{r.get('ms')} ms {r.get('route') or ''} {(r.get('message') or '')[:120]}", flush=True)
    return r


def memory_message(peak_mb, started, cap):
    return (f"killed by the kernel's OOM killer at the {cap} memory cap of its scope "
            f"(peak {peak_mb or 0:,} MB)" + ("" if started else ", before the goal was reached"))


MAX_PER_USE = 4  # goals measured per use: all, or this many at random when a use makes more
MAX_PER_FILE = 8  # then per file: all, or this many at random when its uses make more


def measured_goals(goals, seed=20261221):
    """The goals to measure: of each use, every goal when it makes at most MAX_PER_USE, else
    MAX_PER_USE of them at random (seeded by the use); then of each file, every goal so chosen when
    there are at most MAX_PER_FILE, else MAX_PER_FILE of them at random (seeded by the file)."""
    uses = collections.defaultdict(list)
    for g in goals:
        uses[(g["project"], g["file"], g["occ"])].append(g)
    files = collections.defaultdict(list)
    for use, gs in uses.items():
        if len(gs) > MAX_PER_USE:
            gs = random.Random(f"{seed}/{use[0]}/{use[1]}#{use[2]}").sample(gs, MAX_PER_USE)
        files[use[:2]] += sorted(gs, key=lambda g: (g["occ"], g["k"]))
    out = []
    for f, gs in files.items():
        if len(gs) > MAX_PER_FILE:
            gs = random.Random(f"{seed}/{f[0]}/{f[1]}").sample(gs, MAX_PER_FILE)
        out += gs
    return sorted(out, key=lambda g: (g["project"], g["file"], g["occ"], g["k"]))


def measure_order(goal, seed=20261221):
    """The place of a goal in the measurement order: a hash of its name under a seed, which does not
    depend on the other goals."""
    return hashlib.sha256(f"{seed}/{goal['id']}".encode()).hexdigest()


def cmd_measure(args):
    listed = load(GOALS, {})
    by_id = {g["id"]: g for g in load(CORPUS, {})["goals"]}
    goals = [by_id[i] for name in GROUPS if name in args.goals for i in listed[name][:args.first]]
    goals += control_goals()[:args.first] if "controls" in args.goals else []
    goals = [g for g in goals if not args.only or any(o in g["id"] for o in args.only)]

    measured, date = {m: code_hash(m) for m in args.methods if m not in LEANS}, time.strftime("%Y-%m-%d", time.gmtime())
    files = {}
    for m in args.methods:
        file, tactic = {**METHODS, **OTHERS}[m]
        path = args.out / file
        files[m] = path, load(path, {
            "tactic": tactic, **({"code": {}} if m in measured else {}),
            "limits": {"cpu_seconds": CAP, "wall_seconds": WALL_CAP, "memory": MEMORY}, "results": []})
    lock = threading.Lock()

    def one(goal, method):
        cap = listed["memory"].get(goal["id"])
        r = run_goal(goal, method, cap)
        if r["outcome"] == "memory" and not cap:
            r = run_goal(goal, method, LARGE_MEMORY)
        r.update(cpu=cpu_model(), **({"code": measured[method]} if method in measured else {}))
        path, data = files[method]
        with lock:
            rows = {**{x["id"]: x for x in data["results"]}, r["id"]: r}
            data["results"] = [rows[i] for i in sorted(rows)]
            if method in measured:
                used = {x["code"] for x in data["results"]}
                data["code"] = {c: d for c, d in {measured[method]: date, **data["code"]}.items() if c in used}
                if len(used) == 1:
                    data.pop("note", None)
            save(path, data)

    known = {(m, r["id"]) for m in args.methods for r in files[m][1]["results"]}
    todo = [(g, m) for m in args.methods for g in goals if args.force or (m, g["id"]) not in known]
    print(f"{len(todo)} runs", flush=True)
    with concurrent.futures.ThreadPoolExecutor(max_workers=min(MEASURE_SLOTS, args.jobs)) as pool:
        for done in [pool.submit(one, *gm) for gm in todo]:
            done.result()


def report_text(directory):
    import report
    return report.text(results(directory), others(directory), load(GOALS, {}), load(CORPUS, {}), control_goals(),
                       load(SOURCES, {}), load(HERE / "sample.json", {}))


def results(directory):
    """The results files of METHODS in a directory, which has to have all of them."""
    missing = [file for file, _ in METHODS.values() if not (directory / file).exists()]
    if missing:
        sys.exit(f"{directory} has no {', '.join(missing)}")
    return {m: load(directory / file, {}) for m, (file, _) in METHODS.items()}


def others(directory):
    """The results files of OTHERS in a directory, empty for one that is not there."""
    return {m: load(directory / file, {}) for m, (file, _) in OTHERS.items()}


def figures(directory):
    import plots
    charts = plots.render(results(directory), load(GOALS, {}), load(CORPUS, {}))
    sample = directory / "goals.csv"
    if sample.is_file():
        with sample.open(encoding="utf-8", newline="") as stream:
            charts["paired.svg"] = plots.paired(stream)
    return charts


def cmd_report(args):
    for name, svg in figures(args.out).items():
        (args.out / name).write_text(svg)
    (args.out / TABLE).write_text(report_text(args.out))


def cmd_check(args):
    """The goal lists follow the measurement order, the results files have a sound row for every goal, the
    controls end as CONTROLS expects under `certified_decide`, results.md is the report of the results files,
    and README has their numbers."""
    import report
    listed, controls, files = load(GOALS, {}), control_goals(), results(args.out)
    order = [g["id"] for g in sorted(measured_goals(load(CORPUS, {})["goals"]), key=measure_order)]
    problems = [] if sum((listed[k] for k in GROUPS), []) == order else ["goals.json does not follow the measurement order"]
    optional = others(args.out)
    problems += report.problems(files, optional, order, controls, listed["no_proof"])
    for method, data in {**files, **optional}.items():
        if method in LEANS or not data.get("results"):
            continue
        expected = code_hash(method)
        stale = sum(r.get("code") != expected for r in data["results"])
        if stale:
            problems.append(f"{method}: {stale} rows do not measure checkout {expected}")
    if not (args.out / TABLE).exists() or (args.out / TABLE).read_text() != report_text(args.out):
        problems.append("results.md is not the report of the results files")
    for name, svg in figures(args.out).items():
        path = args.out / name
        if not path.exists() or path.read_text() != svg:
            problems.append(f"{name} does not match the benchmark")
    readme = " ".join(README.read_text().replace("’", "'").split())
    for fact in report.facts(files, listed, load(CORPUS, {}), controls):
        if " ".join(fact.split()) not in readme:
            problems.append(f"README.md does not say:\n{fact}")
    print("\n".join(problems) or "the results agree with goals.json, the controls, results.md and README.md")
    sys.exit(1 if problems else 0)


def cmd_lost(args):
    """Fail when a goal that the results files of DIR prove is not proved here: by name and for each method,
    since equal totals can hide one goal lost for one won."""
    import report
    lost = report.lost(results(pathlib.Path(args.methods[0])), results(args.out))
    print("\n".join(lost) or "no goal is lost")
    sys.exit(1 if lost else 0)


def cmd_code(args):
    for method in ("certified", "observed"):
        print(f"{code_hash(method)}  {({**METHODS, **OTHERS})[method][1]} ({len(code_of(method)):,} modules)")


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("command", choices=["build", "scan", "measure", "report", "check", "lost", "code"])
    parser.add_argument("methods", nargs="*", help=f"for `measure`: {', '.join([*METHODS, *OTHERS])}; for `lost`: a directory")
    parser.add_argument("--only", nargs="*", help="projects to build or scan, or parts of goal names")
    parser.add_argument("--goals", nargs="*", choices=[*GROUPS, "controls"], default=[*GROUPS, "controls"],
                        help="goals to measure (default: all)")
    parser.add_argument("--first", type=int, help="of each of these groups, only the first goals")
    parser.add_argument("--force", action="store_true", help="repeat the runs that a results file has")
    parser.add_argument("--jobs", type=int, default=2, help=f"goals at once, at most {MEASURE_SLOTS}")
    parser.add_argument("--out", type=pathlib.Path, default=HERE, help="directory of the results files and of results.md")
    parser.add_argument("--plain", action="store_true", help="use the job memory limit and /proc")
    global PLAIN
    args = parser.parse_args()
    PLAIN = args.plain
    if args.command == "lost":
        if len(args.methods) != 1 or not pathlib.Path(args.methods[0]).is_dir():
            parser.error("`lost` takes the directory of the earlier results files")
    elif set(args.methods) - {*METHODS, *OTHERS} or (args.command == "measure") != bool(args.methods):
        parser.error(f"`measure` takes methods among {', '.join([*METHODS, *OTHERS])}")
    signal.signal(signal.SIGTERM, stop_live)
    signal.signal(signal.SIGINT, stop_live)
    {"build": cmd_build, "scan": cmd_scan, "measure": cmd_measure, "report": cmd_report,
     "check": cmd_check, "lost": cmd_lost, "code": cmd_code}[args.command](args)


if __name__ == "__main__":
    main()
