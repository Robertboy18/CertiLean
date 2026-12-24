#!/usr/bin/env python3
"""Measure `certified_decide` and `decide +kernel` against `native_decide` on real uses.

The corpus is every `native_decide` of the source files listed in sources.json (cloned read-only
into CORPUS_DIR at the recorded commits). Each use is replaced in place by `audit_decide N`
(CertiLeanAudit.lean), so that every method meets the goal that `native_decide` met in its file.

    python3 run.py build               # compile CertiLeanAudit and the local modules of each project
    python3 run.py scan [--only P ...] # one Lean process per file: the goals native_decide proves
    python3 run.py measure [--methods M ...] [--unlimited] [--resume]
    python3 run.py report              # results.md: summary table, ratios, failure classes

`scan` runs each file with every use measured by `native_decide`; a goal enters corpus.json when
`native_decide` proves it there on Lean 4.37.0. `measure` runs one Lean process per goal and
method (`native`, `kernel` for `decide +kernel`, `certified` for `certified_decide`), at most two
at once, each in a systemd scope with a memory cap. A run is stopped when the goal has used 600 s
of CPU time (or 2400 s of wall clock) since it started. `--unlimited` reruns the goals whose method
stopped at a heartbeat or recursion limit, with `maxHeartbeats 0` and `maxRecDepth 100000`, under
the same caps.

The measured code is that of the checkout at AUDIT_ROOT (default: the checkout of this file), so
that a second checkout can be measured on the same corpus into another results file:

    AUDIT_ROOT=CHECKOUT python3 run.py build --only none   # CertiLeanAudit only
    AUDIT_ROOT=CHECKOUT python3 run.py measure --methods certified --results results-after.json \
        --same-goals results.json --follow

`--same-goals FILE` measures only the runs that FILE has; with `--follow` it keeps measuring those
that appear there later, so that the second checkout follows the first on the same goals. With
`--unlimited` it reruns those of FILE that hit a limit, so that the reruns can go to a file of their
own while FILE is being written (`report` adds results-unlimited.json to results.json and
results-after-unlimited.json to results-after.json); `--max-runs N` stops at N runs:

    AUDIT_ROOT=CHECKOUT python3 run.py measure --methods certified --unlimited \
        --results results-after-unlimited.json --same-goals results-after.json --follow --max-runs 20

A run that something outside the runner killed (a signal that is not the runner's cap) is repeated
into results-rerun.json, which `report` adds to results.json in place of the killed run:

    python3 run.py measure --only GOAL --methods kernel --force --results results-rerun.json

A run that the kernel's OOM killer stopped at the memory cap is recorded as such (outcome `memory`);
`python3 run.py recheck [--results FILE]` finds those recorded as crashed before the runner told
them apart, from the journal, and writes them to the -rerun file.

`report` adds results-kfirst.json, `certified_decide` with Lean's kernel decision first:

    AUDIT_ROOT=CHECKOUT python3 run.py measure --methods certified --results results-kfirst.json \
        --same-goals results.json --jobs 1

Use the same command with results-symbolic.json for the symbolic fallback.
The report also adds results-native.json, `certified_decide +native` (method `certified-native`) on some of
the same goals: a read-only copy of the file that another checkout writes with its copy of this runner, which adds
that method.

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
sys.path.insert(0, str(HERE))
from lex import occurrences  # noqa: E402
sys.path.insert(1, str(HERE.parent))
from proc_usage import cpu_model, sample  # noqa: E402

CORPUS_DIR = pathlib.Path(os.environ.get("CORPUS_DIR", pathlib.Path.home() / ".cache/certilean-decide-corpus"))
BUILD = CORPUS_DIR / "build"
SOURCES = HERE / "sources.json"
CORPUS = HERE / "corpus.json"
RESULTS = HERE / "results.json"
TABLE = HERE / "results.md"
SCANS = CORPUS_DIR / "scans"
LOGS = CORPUS_DIR / "logs"
ELAN = pathlib.Path(os.environ.get("ELAN_HOME", pathlib.Path.home() / ".elan"))
TOOLCHAIN = ELAN / "toolchains/leanprover--lean4---v4.37.0"
LEAN = TOOLCHAIN / "bin/lean"
MATHLIB = CORPUS_DIR / "mathlib4/.lake"
WRAPPER = ROOT / "audit/decide/native/CertiLeanAudit.lean"
AUDIT_BUILD = ROOT / ".lake/build/audit"  # CertiLeanAudit.olean, compiled against ROOT's CertiLean
PLAIN = False
MEASURE_SLOTS = 2  # goals measured at once, over every runner
CAP = 600  # CPU seconds for the goal
WALL_CAP = 2400  # wall-clock seconds for the goal
BUILD_JOBS = 3  # the CPU quota is shared with the measurements
BUILD_SLOTS = threading.Semaphore(BUILD_JOBS)  # compiles at once, over all projects
MEMORY = "36G"  # memory cap of a measurement's scope
BACKGROUND_WEIGHT = 25  # CPU weight of the scope of a scan or a build; a measurement's has the default
NICE = 19  # of every Lean process
MIN_AVAILABLE_GB = 400  # a Lean process is launched only with this much memory available (`free -g`)
MAX_BUSY = 0.85  # and the box at most this busy (`mpstat 5 1`)
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
SYSTEMD = {"XDG_RUNTIME_DIR": "/run/user/1000",
           "DBUS_SESSION_BUS_ADDRESS": "unix:path=/run/user/1000/bus"}  # the user's systemd
LIBRARIES = ("Init", "Std", "Lean", "Lake", "Mathlib", "Batteries", "Aesop", "Qq", "Plausible",
             "ProofWidgets", "ImportGraph", "LeanSearchClient", "Archive", "Counterexamples")


def lean_path(project=None):
    roots = [ROOT / ".lake/build/lib/lean", MATHLIB / "build/lib/lean"]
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
    """The source with each use replaced by `audit_decide N`, importing CertiLeanAudit first."""
    _, body, _ = split_header(src)
    occs = occurrences(src)
    out, last = [], body
    for n, (s, e) in enumerate(occ for occ in occs if occ[0] >= body):
        out.append(src[last:s])
        out.append(f"audit_decide {n}")
        last = e
    out.append(src[last:])
    head = "import CertiLeanAudit\n" + "".join(f"import {m}\n" for m in imports)
    return head + "".join(out)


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


ROOM = threading.Lock()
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
    with ROOM:
        while available_gb() < MIN_AVAILABLE_GB or busy() > MAX_BUSY:
            print("waiting for room", flush=True)
            time.sleep(30)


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
             background=False):
    """Run Lean on `lean_file` in a systemd scope, at nice NICE; stop it when it has used `cap` s of
    CPU time after the target starts (an `event: start` line in `events`), or WALL_CAP s of wall
    clock after the start, or `before_start` s after launch without a start. The cap is on CPU time
    since the box's CPU quota is shared: a run gets a share of a core that depends on the other jobs.
    A measurement's scope has the default CPU weight (100); a `background` run's (a scan) has
    BACKGROUND_WEIGHT, so that it takes little CPU from measurements running at the same time.
    Returns (rc, output, seconds, peak RSS in MB, stopped: None, "cpu", "wall" or "memory", CPU
    seconds of the scope after the start). "memory": the kernel killed Lean at the memory cap; the
    peak is then that of the scope (polled each second), since /usr/bin/time is stopped with it."""
    wait_for_room()
    stats = pathlib.Path(str(events) + ".time")
    stats.unlink(missing_ok=True)
    inner = (f"prlimit --pid $$ --core=1:1; export LEAN_NUM_THREADS=6; exec nice -n {NICE} "
             f"/usr/bin/time -o {stats} -f '%M %e' {LEAN} -DElab.async=false {lean_file}")
    env = dict(os.environ, LEAN_PATH=lean_path(project), AUDIT_OUT=str(events), **env_extra,
               **SYSTEMD)
    unit = f"nb-{os.getpid()}-{threading.get_ident()}-{time.time_ns()}.scope"
    weight = ["-p", f"CPUWeight={BACKGROUND_WEIGHT}"] if background else []
    cmd = ["systemd-run", "--user", "--scope", "-q", f"--unit={unit}", "--slice=leancodegen.slice",
           *weight, "-p", f"MemoryMax={memory}", "-p", "MemorySwapMax=0", "bash", "-c", inner]
    if PLAIN:
        cmd = ["bash", "-c", 'exec nice "$@"', "lean", "-n", str(NICE), str(LEAN),
               "-DElab.async=false", str(lean_file)]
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
                                            "--slice=leancodegen.slice", "-p",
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
    env = dict(os.environ, **SYSTEMD)
    olean = AUDIT_BUILD / "CertiLeanAudit.olean"
    # A running measurement loads the olean: it is only rewritten when the wrapper changed.
    if not olean.exists() or olean.stat().st_mtime < WRAPPER.stat().st_mtime:
        wait_for_room()
        r = build_command(["systemd-run", "--user", "--scope", "-q", "--slice=leancodegen.slice",
                            "-p", "MemoryMax=16G", "-p", "MemorySwapMax=0", "bash", "-c",
                            f"prlimit --pid $$ --core=1:1; export LEAN_NUM_THREADS=6; exec nice -n {NICE} "
                            f"lake env lean -o {olean} {WRAPPER}"], cwd=ROOT, env=env)
        if r.returncode:
            sys.exit("CertiLeanAudit does not compile")
    projects = [p for p in load(SOURCES, {})["projects"]
                if p.get("modules") and (not args.only or p["name"] in args.only)]
    with concurrent.futures.ThreadPoolExecutor(max_workers=len(projects) or 1) as pool:
        list(pool.map(build_project, projects))


def goal_id(project, file, occ, k):
    return f"{project}/{file}#{occ}.{k}"


def cmd_scan(args):
    sources = load(SOURCES, {})
    corpus = load(CORPUS, {"goals": [], "files": []})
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
                    f.write_text(transform(src, adapted))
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
                for l in lines:
                    if l["outcome"] != "proved":
                        continue
                    line, col = pos[l["occ"]] if l["occ"] < len(pos) else (None, None)
                    corpus["goals"].append({
                        "id": goal_id(p["name"], file, l["occ"], l["k"]), "project": p["name"],
                        "repo": p["repo"], "commit": p["commit"], "file": file, "line": line,
                        "column": col, "occ": l["occ"], "k": l["k"], "statement": l["statement"],
                        "native_scan_ms": l["ms"]})
            corpus["files"].append(record)
            print(f"scan {p['name']}/{file}: {record['outcome']} "
                  f"{record.get('proved', '')}/{record['uses']} {record.get('reason') or ''}", flush=True)
            save(CORPUS, corpus)


METHODS = ("native", "kernel", "certified")
LIMIT = re.compile(r"maximum number of heartbeats|deterministic\) timeout|maximum recursion depth|"
                   r"proof checking limit|heartbeat limit")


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


def events_file(goal_id, method, unlimited):
    """The file of the wrapper's JSON lines for a run (with the log and /usr/bin/time's output next
    to it, with .log and .time added)."""
    stem = re.sub(r"[^\w.-]", "_", f"{goal_id}__{method}{'__u' if unlimited else ''}")
    return LOGS / f"{stem}.jsonl"


def run_goal(goal, method, unlimited, sources):
    p = next(p for p in sources["projects"] if p["name"] == goal["project"])
    src = (CORPUS_DIR / p["dir"] / goal["file"]).read_text(errors="replace")
    imports = next(f["imports"] for f in load(CORPUS, {})["files"]
                   if f["project"] == goal["project"] and f["file"] == goal["file"])
    LOGS.mkdir(parents=True, exist_ok=True)
    events = events_file(goal["id"], method, unlimited)
    events.unlink(missing_ok=True)
    with measure_slot(), tempfile.TemporaryDirectory(prefix="nb-") as tmp:
        f = pathlib.Path(tmp) / "Goal.lean"
        f.write_text(transform(src, imports))
        stage_includes(src, CORPUS_DIR / p["dir"] / goal["file"], f.parent)
        env = {"AUDIT_TARGET": f"{goal['occ']}:{goal['k']}", "AUDIT_METHOD": method}
        if unlimited:
            env["AUDIT_UNLIMITED"] = "1"
        load_at_start = round(os.getloadavg()[0], 1)
        rc, output, seconds, rss, stopped, cpu = lean_run(f, env, goal["project"], MEMORY, events,
                                                          log=str(events) + ".log")
    lines = jsonl(events)
    done = next((l for l in lines if l.get("event") == "done"), None)
    start = next((l for l in lines if l.get("event") == "start"), None)
    started = start is not None
    r = {"id": goal["id"], "method": method, "unlimited": unlimited, "process_seconds": seconds,
         "peak_rss_mb": rss, "load": load_at_start,
         "goal_cpu_seconds": round(cpu, 2) if cpu is not None else None,
         "heartbeats_before": start.get("heartbeats_before") if start else None}
    if done:
        r.update(outcome=done["outcome"], ms=done["ms"], us=done.get("us"), route=done.get("route"),
                 axioms=done.get("axioms"), message=done.get("message"),
                 tactic_ms=done.get("tactic_ms"), kernel_ms=done.get("kernel_ms"),
                 cpu_ms=done.get("cpu_ms"), thread_cpu_us=done.get("thread_cpu_us"))
        if r["outcome"] == "proved" and method != "native" and not set(r["axioms"]) <= ALLOWED:
            r.update(outcome="failed", message=f"axioms {r['axioms']}")
    elif stopped == "memory":
        r.update(outcome="memory", stopped=stopped, message=memory_message(rss, started))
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
    print(f"{goal['id']} {method}{' unlimited' if unlimited else ''}: {r['outcome']} "
          f"{r.get('ms')} ms {r.get('route') or ''} {(r.get('message') or '')[:120]}", flush=True)
    return r


def memory_message(peak_mb, started):
    return (f"killed by the kernel's OOM killer at the {MEMORY} memory cap of its scope "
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
    depend on the other goals, so that the goals measured by any time are the first goals of one order
    among the goals chosen. The order is fixed in advance; the corpus it orders is not, when it grows
    while the measurement runs."""
    return hashlib.sha256(f"{seed}/{goal['id']}".encode()).hexdigest()


def key(r):
    return (r["id"], r["method"], r["unlimited"])


def cmd_measure(args):
    sources = load(SOURCES, {})
    corpus = load(CORPUS, {})
    path = pathlib.Path(args.results) if args.results else RESULTS
    results = load(path, {"commit": None, "results": []})

    def git(*a):
        return subprocess.run(["git", "-C", str(ROOT), *a], capture_output=True,
                              text=True).stdout.strip()

    # The measured code: the tree of CertiLean/ and of the wrapper (a commit of other files keeps it).
    tree = " ".join(git("rev-parse", f"HEAD:{p}")
                    for p in ("CertiLean", "audit/decide/native/CertiLeanAudit.lean"))
    if git("status", "--porcelain", "CertiLean", "audit/decide/native/CertiLeanAudit.lean"):
        sys.exit("CertiLean/ or the wrapper has uncommitted changes")
    if results.get("tree") not in (None, tree) and not args.any_commit:
        sys.exit(f"{path.name} is of tree {results['tree']}, the checkout is {tree}")
    cpu = cpu_model()
    results.update(commit=git("rev-parse", "HEAD"), tree=tree)
    if not results["results"]:
        results.update(cpu=cpu, cores=os.cpu_count())
    elif results.get("cpu") != cpu:
        # Preserve the processor of older rows before dropping the file-wide label.
        for row in results["results"]:
            row.setdefault("cpu", results.get("cpu"))
        results.pop("cpu", None)
        results.pop("cores", None)
    known = {key(r): r for r in results["results"]}
    goals = [g for g in measured_goals(corpus["goals"])
             if not args.only or any(o in g["id"] for o in args.only)]
    rng = random.Random(args.seed)
    if args.limit:
        goals = rng.sample(goals, min(args.limit, len(goals)))
    goals.sort(key=lambda g: measure_order(g, args.seed))

    def runs():
        """The runs to do: with --same-goals, only those of which that results file has a run (with
        --unlimited, a run under the file's options that hit a limit, else this file's own); with
        --max-runs, at most that many in this results file in all."""
        same = {key(r): r for r in load(pathlib.Path(args.same_goals), {}).get("results", [])} \
            if args.same_goals else None
        todo = []
        for g in goals:
            for m in args.methods:
                if args.unlimited:
                    prev = (same if same is not None else known).get((g["id"], m, False))
                    if not prev or prev["outcome"] == "proved" or not LIMIT.search(prev.get("message") or ""):
                        continue
                elif same is not None and (g["id"], m, False) not in same:
                    continue
                if (g["id"], m, args.unlimited) in known and not args.force:
                    continue
                todo.append((g, m))
        if args.max_runs is not None:
            todo = todo[:max(0, args.max_runs - done())]
        return todo

    def done():
        return sum(r["unlimited"] == args.unlimited and r["method"] in args.methods
                   for r in known.values())

    lock = threading.Lock()

    def one(gm):
        r = run_goal(gm[0], gm[1], args.unlimited, sources)
        r["cpu"] = cpu
        with lock:
            known[key(r)] = r
            results["results"] = sorted(known.values(), key=key)
            save(path, results)

    while True:
        todo = runs()
        print(f"{len(todo)} runs", flush=True)
        if todo:
            with concurrent.futures.ThreadPoolExecutor(max_workers=min(2, args.jobs)) as pool:
                list(pool.map(one, todo))
        if not args.follow or args.max_runs is not None and done() >= args.max_runs:
            break
        if not todo:
            time.sleep(60)  # --follow: wait for new runs in the --same-goals file


def with_unlimited(name):
    """The results file `name`.json with the runs of `name`-unlimited.json (the reruns without
    limits, written by another runner) and of `name`-rerun.json (runs repeated because something
    outside the runner killed them) added; a run of those files replaces the same run of `name`.json."""
    results = load(HERE / f"{name}.json", {})
    extra = [r for f in ("unlimited", "rerun")
             for r in load(HERE / f"{name}-{f}.json", {}).get("results", [])]
    if extra:
        results["results"] = sorted({key(r): r for r in results.get("results", []) + extra}.values(),
                                    key=key)
    return results


def journal(*args, grep):
    """The messages of the journal (`--user` or `-k` in `args`) that match the regular expression
    `grep`."""
    return subprocess.run(["journalctl", *args, "-o", "cat", "-g", grep], capture_output=True,
                          text=True, env=dict(os.environ, **SYSTEMD)).stdout


def cmd_recheck(args):
    """The runs of the results file that ended on a signal with no result and that the kernel's OOM
    killer stopped at their scope's memory cap: recorded as crashed before lean_run told such runs
    apart, they are written to the file's -rerun file as stopped at the memory cap, with the
    anonymous RSS that the kernel log gives for the killed process. The scope of a run is found in
    the user journal by the run's /usr/bin/time output file (its last scope, if there are
    several)."""
    path = pathlib.Path(args.results) if args.results else RESULTS
    rerun = path.with_name(f"{path.stem}-rerun.json")
    out = load(rerun, {"results": []})
    known = {key(r): r for r in out["results"]}
    for r in load(path, {}).get("results", []):
        reached = not (r.get("message") or "").startswith("the goal was not reached")
        if r["outcome"] != "crashed" or not re.search(r"exit status -\d+$", r.get("message") or ""):
            continue
        stats = f"{events_file(r['id'], r['method'], r['unlimited'])}.time"
        units = re.findall(r"Started (\S+\.scope)",
                           journal("--user", grep=re.escape(f"-o {stats} ")))
        unit = units[-1] if units else None
        if not unit or not journal("--user",
                                   grep=re.escape(f"{unit}: Failed with result 'oom-kill'")):
            continue
        pid = re.search(r"task_memcg=\S*/" + re.escape(unit) + r",task=\w+,pid=(\d+)",
                        journal("-k", grep=re.escape(unit)))
        killed = pid and re.search(r"anon-rss:(\d+)kB",
                                   journal("-k", grep=f"Killed process {pid.group(1)} "))
        peak = int(killed.group(1)) // 1024 if killed else None
        known[key(r)] = dict(r, outcome="memory", stopped="memory", peak_rss_mb=peak,
                             message=memory_message(peak, reached),
                             recheck=f"{unit}: oom-kill in the user journal, "
                                     "anon-rss in the kernel log")
        print(f"{r['id']} {r['method']}: {known[key(r)]['message']}")
    out["results"] = sorted(known.values(), key=key)
    if out["results"]:
        save(rerun, out)


def cmd_report(args):
    import report
    report.main(load(SOURCES, {}), load(CORPUS, {}), with_unlimited("results"), TABLE,
                load(HERE / "sample.json", {}), args, with_unlimited("results-after"),
                load(HERE / "results-native.json", {}), load(HERE / "results-final.json", {}),
                load(HERE / "results-kfirst.json", {}), load(HERE / "results-symbolic.json", {}))


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("command", choices=["build", "scan", "measure", "recheck", "report"])
    parser.add_argument("--only", nargs="*")
    parser.add_argument("--methods", nargs="*", default=list(METHODS))
    parser.add_argument("--unlimited", action="store_true")
    parser.add_argument("--plain", action="store_true", help="use the job memory limit and /proc")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--resume", action="store_true", help="keep completed measurements (default)")
    mode.add_argument("--force", action="store_true")
    parser.add_argument("--any-commit", action="store_true")
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--limit", type=int)
    parser.add_argument("--seed", type=int, default=20261221)
    parser.add_argument("--results", help="results file (default results.json)")
    parser.add_argument("--same-goals", help="measure only the runs that this results file has")
    parser.add_argument("--follow", action="store_true",
                        help="keep measuring the runs that appear in the --same-goals file")
    parser.add_argument("--max-runs", type=int,
                        help="measure until the results file has this many runs of these methods")
    global PLAIN
    args = parser.parse_args()
    PLAIN = args.plain
    signal.signal(signal.SIGTERM, stop_live)
    signal.signal(signal.SIGINT, stop_live)
    {"build": cmd_build, "scan": cmd_scan, "measure": cmd_measure, "recheck": cmd_recheck,
     "report": cmd_report}[args.command](args)


if __name__ == "__main__":
    main()
