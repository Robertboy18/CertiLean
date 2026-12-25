#!/usr/bin/env python3
"""Run `certified_decide` on the closed goals of corpus.json, one Lean process per goal.

Each goal is checked in its own file, by `lake env lean`, inside a `systemd-run --user --scope`
with a memory cap (16G by default), at most two processes at a time. A goal is proved when Lean
reports no error and the theorem depends on no axiom other than propext, Classical.choice and
Quot.sound. The route of a proof is the one that `certified_decide` recorded
(`CertiLean.Tactic.Decide.lastRoute`): `run` (the Lean source → C claim of the decision function and a
checked run of its C code), `kernel` (the kernel evaluates the decision in the claim of the root),
`decide` (direct kernel decision) or `symbolic` (symbolic evaluation). The last two routes
prove the source goal without a claim about C code.

    python3 audit/decide/run.py run [--only ID ...] [--resume]   # writes results.json, results.md
    python3 audit/decide/run.py check                            # results agree with corpus.json

results.json records the commit of the run, which must have no uncommitted Lean file, and
results.md is its table; both are written after each goal. `--resume` and `--only` keep the results
of the same commit. Goals run at Lean's default `maxHeartbeats` (200000). `check` fails when a goal
expected to be proved is not, when a goal labeled impossible is proved, when a goal labeled
heartbeats is proved or its first line of Lean's error is not the `message` of corpus.json, or when
results.md is not the table of results.json.
"""

import argparse
import concurrent.futures
import json
import os
import pathlib
import re
import signal
import subprocess
import sys
import tempfile
import time

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parent.parent
CORPUS = HERE / "corpus.json"
RESULTS = HERE / "results.json"
TABLE = HERE / "results.md"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

FOOTER = """
set_option Elab.async false
set_option maxRecDepth 4000

theorem auditGoal : {statement} := by certified_decide

open Lean in
run_meta do
  let route := ((CertiLean.Tactic.Decide.lastRoute.getState (← getEnv)).map toString).getD "other"
  logInfo m!"route: {{route}}"

#print axioms auditGoal
"""


def source(corpus, goal):
    """The Lean file of one goal."""
    imports = ["CertiLean.Tactic.Decide"] + corpus["imports"].get(goal["file"], [])
    head = "".join(f"import {m}\n" for m in imports)
    return head + "\n" + corpus["preambles"].get(goal["file"], "") + FOOTER.format(
        statement=goal["statement"])


def commit():
    """The commit of the checkout, or an error when a Lean file differs from it."""
    git = ["git", "-C", str(ROOT)]
    dirty = subprocess.run(git + ["status", "--porcelain", "--", "*.lean"], capture_output=True,
                           text=True, check=True).stdout
    if dirty:
        sys.exit(f"uncommitted Lean files:\n{dirty}")
    return subprocess.run(git + ["rev-parse", "HEAD"], capture_output=True, text=True,
                          check=True).stdout.strip()


def available_gb():
    for line in open("/proc/meminfo"):
        if line.startswith("MemAvailable:"):
            return int(line.split()[1]) / 2**20
    return float("inf")


def busy(seconds=5):
    """The fraction of CPU time not idle over `seconds`."""
    def sample():
        fields = [int(x) for x in open("/proc/stat").readline().split()[1:]]
        return sum(fields), fields[3] + fields[4]
    total0, idle0 = sample()
    time.sleep(seconds)
    total1, idle1 = sample()
    return 1 - (idle1 - idle0) / max(1, total1 - total0)


def wait_for_room(args):
    while available_gb() < args.min_available_gb or busy() > args.max_busy:
        time.sleep(300)


def outcome(output, rc):
    """The verdict of one Lean run from its messages."""
    errors = [m.group(1) for m in re.finditer(r"error: (.*)", output)]
    route = re.search(r"route: (\w+)", output)
    axioms = re.search(r"'auditGoal' depends on axioms: \[([^\]]*)\]", output)
    used = sorted(a.strip() for a in axioms.group(1).split(",")) if axioms else []
    printed = axioms is not None or "'auditGoal' does not depend on any axioms" in output
    if "PANIC" in output:
        errors.append("Lean panicked")
    proved = rc == 0 and not errors and printed and set(used) <= ALLOWED
    return {
        "outcome": "proved" if proved else "failed",
        "route": route.group(1) if route and proved else None,
        "axioms": used,
        "message": None if proved else (errors[0] if errors else f"exit status {rc}"),
    }


def plain_goal(lean, timeout):
    """Run a single goal in a new process group under the scheduler's memory limit."""
    from proc_usage import cpu_model, sample
    start = time.monotonic()
    peak = 0
    cpu = None
    reason = None
    with tempfile.TemporaryFile(mode="w+") as log:
        proc = subprocess.Popen(["bash", "-c", 'exec nice -n 19 lake env lean "$1"', "lean", str(lean)],
                                cwd=ROOT, stdout=log, stderr=subprocess.STDOUT,
                                start_new_session=True)
        while proc.poll() is None:
            current, rss = sample(proc.pid)
            if current is not None:
                cpu = current
            peak = max(peak, rss)
            if cpu is not None and cpu >= 600:
                reason = "600 s of CPU time"
            elif time.monotonic() - start >= timeout:
                reason = f"{timeout} s of wall time"
            if reason:
                os.killpg(proc.pid, signal.SIGKILL)
                proc.wait()
                break
            time.sleep(0.2)
        log.seek(0)
        output, rc = log.read(), proc.returncode
    if reason:
        output += f"\nerror: no result within {reason}"
    return output, rc, dict(peak_rss_mb=peak, seconds=round(time.monotonic() - start, 2),
                            cpu_seconds=cpu, cpu=cpu_model())


def run_goal(corpus, goal, args):
    if not args.plain:
        wait_for_room(args)
    with tempfile.TemporaryDirectory(prefix="decide-") as tmp:
        lean = pathlib.Path(tmp) / "Goal.lean"
        lean.write_text(source(corpus, goal))
        stats = pathlib.Path(tmp) / "time"
        inner = ("prlimit --pid $$ --core=1:1; export LEAN_NUM_THREADS=6; exec nice -n 19 "
                 f"/usr/bin/time -o {stats} -f '%M %e' "
                 f"lake env timeout -k 30 {args.timeout} lean {lean}")
        scope = ["systemd-run", "--user", "--scope", "-q", "-p", f"MemoryMax={args.memory}",
                 "-p", "MemorySwapMax=0"]
        if args.slice:
            scope.append(f"--slice={args.slice}")
        if args.plain:
            output, rc, usage = plain_goal(lean, args.timeout)
        else:
            try:
                done = subprocess.run(scope + ["bash", "-c", inner], cwd=ROOT, capture_output=True,
                                      text=True, timeout=args.timeout + 120)
                output, rc = done.stdout + done.stderr, done.returncode
                if rc == 124:
                    output += f"\nerror: no result within {args.timeout} s"
            except subprocess.TimeoutExpired as e:
                output, rc = (e.stdout or b"").decode() + f"\nerror: no result within {args.timeout} s", 1
        result = {"id": goal["id"], **outcome(output, rc)}
        if args.plain:
            result.update(usage)
        elif stats.exists() and stats.read_text().split():
            rss, seconds = stats.read_text().split()[-2:]
            result["seconds"], result["peak_rss_mb"] = float(seconds), int(rss) // 1024
    print(f"{result['id']}: {result['outcome']} {result['route'] or result['message']}",
          flush=True)
    return result


def table(corpus, run):
    """The Markdown table of the results, per upstream file, with every goal not proved."""
    results = run["results"]
    by_id = {r["id"]: r for r in results}
    files = list(dict.fromkeys(g["file"] for g in corpus["goals"]))
    lines = ["# `certified_decide` on the goals of corpus.json", "",
             f"Written by `run.py` from results.json, at commit {run['commit']}, "
             "at the default maxHeartbeats 200000.", "",
             "| Upstream file | Goals | Proved | Direct | Symbolic | Run (C) | Kernel (C) | "
             "Not proved |",
             "| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |"]
    totals = [0] * 7
    for f in files:
        rs = [by_id[g["id"]] for g in corpus["goals"] if g["file"] == f and g["id"] in by_id]
        row = [len(rs), sum(r["outcome"] == "proved" for r in rs),
               *(sum(r["route"] == route for r in rs) for route in ("decide", "symbolic", "run", "kernel")),
               sum(r["outcome"] != "proved" for r in rs)]
        totals = [a + b for a, b in zip(totals, row)]
        lines.append(f"| `{f}` | " + " | ".join(map(str, row)) + " |")
    lines.append("| **Total** | " + " | ".join(f"**{n}**" for n in totals) + " |")
    lines += ["", "| Goal | Statement | Result |", "| --- | --- | --- |"]
    for g in corpus["goals"]:
        r = by_id.get(g["id"])
        if r is None or r["outcome"] == "proved":
            continue
        verdict = (f"{g['reason']} Lean reports: {r['message']}" if "reason" in g
                   else f"not proved: {r['message']}")
        statement, verdict = (t.replace("|", "\\|") for t in (g["statement"], verdict))
        lines.append(f"| `{g['id']}` | `{statement}` | {verdict} |")
    return "\n".join(lines) + "\n"


def check(corpus, run):
    by_id = {r["id"]: r for r in run["results"]}
    problems = []
    for g in corpus["goals"]:
        r = by_id.get(g["id"])
        if r is None:
            problems.append(f"{g['id']}: no result")
        elif g["expected"] == "proved" and r["outcome"] != "proved":
            problems.append(f"{g['id']}: expected a proof: {r['message']}")
        elif g["expected"] == "impossible" and r["outcome"] == "proved":
            problems.append(f"{g['id']}: labeled impossible but proved")
        elif g["expected"] == "heartbeats" and r["outcome"] == "proved":
            problems.append(f"{g['id']}: labeled heartbeats but proved")
        elif g["expected"] == "heartbeats" and r["message"] != g["message"]:
            problems.append(f"{g['id']}: expected {g['message']!r}: {r['message']}")
    if TABLE.read_text() != table(corpus, run):
        problems.append("results.md is not the table of results.json")
    return problems


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("command", choices=["run", "check"])
    parser.add_argument("--plain", action="store_true", help="use the job memory limit and /proc")
    parser.add_argument("--jobs", type=int, default=2, help="Lean processes at once (at most 2 unless --plain)")
    parser.add_argument("--memory", default="16G", help="MemoryMax of each scope")
    parser.add_argument("--slice", help="systemd slice of the scopes")
    parser.add_argument("--timeout", type=int, default=None, help="seconds per goal")
    parser.add_argument("--min-available-gb", type=float, default=0,
                        help="wait before a launch while less memory is available")
    parser.add_argument("--max-busy", type=float, default=1.0,
                        help="wait before a launch while the CPUs are busier than this fraction")
    parser.add_argument("--only", nargs="*", help="goal ids to rerun, keeping the other results")
    parser.add_argument("--resume", action="store_true",
                        help="keep the results of results.json and run the other goals")
    args = parser.parse_args()
    if args.timeout is None:
        args.timeout = 2400 if args.plain else 1800
    corpus = json.loads(CORPUS.read_text())
    if args.command == "check":
        problems = check(corpus, json.loads(RESULTS.read_text()))
        print("\n".join(problems) or f"{len(corpus['goals'])} goals agree with corpus.json")
        sys.exit(1 if problems else 0)
    head = commit()
    known = {}
    if (args.only or args.resume) and RESULTS.exists():
        previous = json.loads(RESULTS.read_text())
        if previous["commit"] != head:
            sys.exit(f"results.json is of commit {previous['commit']}, the checkout is {head}")
        known = {r["id"]: r for r in previous["results"]}
    goals = [g for g in corpus["goals"] if (not args.only or g["id"] in args.only)
             and not (args.resume and g["id"] in known)]

    def save():
        run = {"commit": head,
               "results": [known[g["id"]] for g in corpus["goals"] if g["id"] in known]}
        RESULTS.write_text(json.dumps(run, indent=1, ensure_ascii=False) + "\n")
        TABLE.write_text(table(corpus, run))
        return run

    jobs = args.jobs if args.plain else min(2, args.jobs)
    with concurrent.futures.ThreadPoolExecutor(max_workers=max(1, jobs)) as pool:
        for done in concurrent.futures.as_completed(
                [pool.submit(run_goal, corpus, g, args) for g in goals]):
            result = done.result()
            known[result["id"]] = result
            save()
    print(table(corpus, save()))


if __name__ == "__main__":
    main()
