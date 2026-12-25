"""The summary table of the `native_decide` benchmark (`python3 run.py report`): results.md from
sources.json, corpus.json, sample.json, results.json, results-after.json (certified_decide of the
checkout with the fix, the column `fix`), results-final.json (certified_decide of the final form of the
fix, on some goals), results-kfirst.json (certified_decide with Lean's kernel decision first, the column
`kernel first`), results-symbolic.json (the symbolic fallback) and results-native.json
(`certified_decide +native`, measured on another checkout with a copy of this runner on the same goals;
a read-only copy of its file)."""

import collections
import re
import statistics

from run import LIMIT, MAX_PER_FILE, MAX_PER_USE, measure_order, measured_goals

# The goals that no proof in Lean 4.37.0 reaches, each confirmed from its source. They are listed once,
# and no count or percentage of the tables has them.
PRINTED = ("needs the string that `Std.Format.be` prints, a private partial definition of "
           "Init/Data/Format/Basic.lean of which Lean states no equation")
UNPROVABLE = {
    "lean4/tests/elab/nativeReflBackdoor.lean#0.0":
        "false: it says `f true = false` for `def f b := b`; `native_decide` runs the replacement that "
        "`implemented_by` names, and the kernel proves the negation",
    "lean4/tests/elab/dynamic.lean#0.0":
        "`Dynamic.mk` and `Dynamic.get?` are opaque (Init/Dynamic.lean), and Lean states no theorem about "
        "them",
    "mathlib4/MathlibTest/Algebra/Polynomial.lean#1.0": PRINTED,
    "mathlib4/MathlibTest/Algebra/Polynomial.lean#7.0": PRINTED,
}
# The failure classes of certified_decide, in the order in which they are tried. Each rule is
# (class, pattern on the failure message, detail); the detail is a string or a function of the match.
IMPOSSIBLE = "IMPOSSIBLE"
LIMITED = "at a limit"
UNSUPPORTED = "unsupported construct"
OTHER = "other"
RULES = [
    (IMPOSSIBLE, r"the proposition is false|proved that the proposition\s[\s\S]*?\sis false",
     "false in Lean's logic: native_decide proves it through compiled code that disagrees with the "
     "definitions"),
    (IMPOSSIBLE, r"cannot unfold the partial definition `([^`]+)`",
     lambda m: f"partial definition without equations ({m.group(1)})"),
    (IMPOSSIBLE, r"opaque (?:constant|definition) `?([\w.']+)",
     lambda m: f"opaque definition without equations ({m.group(1)})"),
    (UNSUPPORTED, r"certify rejects the (?:root|decision function) [^:]+: ([^:\n]+): ([^\n]+)",
     lambda m: f"{m.group(1).strip()}: {m.group(2).strip()}"),
    (UNSUPPORTED, r"certify states no level-3 claim for the root [^:]+: ([^\n]+)",
     lambda m: f"no Lean source → C claim: {m.group(1).strip()}"),
    (UNSUPPORTED, r"no Decidable instance", "no Decidable instance"),
    (UNSUPPORTED, r"the proposition has (free variables|metavariables)",
     lambda m: f"the proposition has {m.group(1)}"),
    (UNSUPPORTED, r"universe polymorphic", "universe polymorphic proposition"),
]
# Evidence from the run of decide +kernel on the same goal that no proof exists: it proves the
# negation. A run of decide +kernel that gets stuck is no such evidence (Lean test 1921 is stuck at
# USize.size, and the test proves the same proposition by `simp`).
KERNEL_RULES = [
    (IMPOSSIBLE, RULES[0][1], f"{RULES[0][2]} (decide +kernel proves its negation)"),
]
# The limits a run can stop at, by their messages: every heartbeat limit in the result files is the
# elaboration's (at `isDefEq`, `whnf` or certify's proof checking), none the kernel's.
LIMITS = [
    (r"\(kernel\) deterministic timeout", "the kernel's heartbeat limit"),
    (r"maximum recursion depth", "the elaboration's recursion limit (maxRecDepth)"),
    (r"maximum number of heartbeats|deterministic\) timeout|proof checking limit|heartbeat limit",
     "the elaboration's heartbeat limit (maxHeartbeats)"),
]
DEEP = r"\(kernel\) deep recursion detected"


def limit_name(msg):
    return next((name for pattern, name in LIMITS if re.search(pattern, msg)), "Lean's limit")


# The size of corpus.json while the recorded runs were measured: when they started (the measured tree
# of commit 60db51a987) and when the last scans were added.
GROWTH = [("60db51a987", 353), ("79f7548ee9", 609)]


def one_line(s):
    return re.sub(r"\s+", " ", s).strip()


def pct(a, b):
    return f"{100 * a / b:.0f}%" if b else "-"


def quantiles(xs):
    xs = sorted(xs)
    if not xs:
        return None
    q = statistics.quantiles(xs, n=20, method="inclusive") if len(xs) > 1 else [xs[0]] * 19
    return {"n": len(xs), "min": xs[0], "p10": q[1], "p25": q[4], "median": statistics.median(xs),
            "p75": q[14], "p90": q[17], "max": xs[-1]}


def fmt_ratio(x):
    if x is None:
        return "-"
    if x >= 100:
        return f"{x:,.0f}×"
    if x >= 10:
        return f"{x:.1f}×"
    return f"{x:.2f}×"


def seconds(us):
    return f"{us / 1e6:.2f} s" if us is not None else "-"


def us_of(r):
    """The CPU time of a run in µs: that of the measuring thread, or of the process (with its threads
    and child processes, in 10 ms ticks) when that is larger."""
    if r is None:
        return None
    if r.get("thread_cpu_us") is not None:
        return max(r["thread_cpu_us"], 1000 * (r.get("cpu_ms") or 0))
    return wall_us(r)


def wall_us(r):
    if r is None:
        return None
    if r.get("us") is not None:
        return r["us"]
    return r["ms"] * 1000 if r.get("ms") is not None else None


def hit_limit(r):
    return r is not None and r["outcome"] == "failed" and bool(LIMIT.search(r.get("message") or ""))


def outcome(r):
    return "failed at a limit" if hit_limit(r) else \
        "stopped at the memory cap" if r["outcome"] == "memory" else r["outcome"]


def classify(c, cu, fixed=None, kernel=None):
    """The failure class of certified_decide on a goal and its detail: `c` the run under the file's
    options, `cu` the rerun without limits (or None), `fixed` the run of the checkout with the fix
    under the file's options, for the base checkout (or None), `kernel` the run of decide +kernel (or
    None): when that shows that no evaluation proves the proposition, the goal is IMPOSSIBLE whatever
    stopped `c`."""
    for cls, pattern, detail in KERNEL_RULES if kernel is not None else []:
        if re.search(pattern, kernel.get("message") or ""):
            return cls, detail
    msg = c.get("message") or ""
    for cls, pattern, detail in RULES[:3]:
        m = re.search(pattern, msg)
        if m:
            return cls, detail(m) if callable(detail) else detail
    if c["outcome"] == "timeout" or LIMIT.search(msg):
        what = f"the time cap: {c['message']} under the file's options" if c["outcome"] == "timeout" \
            else f"{limit_name(msg)} under the file's options, after {seconds(us_of(c))}"
        if cu is None and fixed is not None:
            return LIMITED, f"{what}; with the fix: " + (
                f"proved in {seconds(us_of(fixed))}" if fixed["outcome"] == "proved" else
                outcome(fixed) if fixed["outcome"] == "timeout" or hit_limit(fixed) else
                "%s, %s" % classify(fixed, None))
        if cu is None:
            return LIMITED, f"{what} (no rerun without limits)"
        if cu["outcome"] == "proved":
            return LIMITED, f"{what}; proved without limits in {seconds(us_of(cu))} " \
                            f"({fmt_ratio(us_of(cu) / max(1, us_of(c)))} that time)" \
                if c["outcome"] != "timeout" else f"{what}; proved without limits in {seconds(us_of(cu))}"
        if cu["outcome"] == "timeout":
            return LIMITED, f"{what}; without limits: {cu['message']}"
        c, msg = cu, cu.get("message") or ""
    if re.search(DEEP, msg):
        m = re.search(RULES[3][1], msg)
        return LIMITED, "the kernel's recursion depth (deep recursion)" + (
            f", in {m.group(1).strip()}: {m.group(2).strip()}" if m else "")
    for cls, pattern, detail in RULES[3:]:
        m = re.search(pattern, msg)
        if m:
            return cls, detail(m) if callable(detail) else detail
    if c["outcome"] in ("crashed", "memory"):
        return OTHER, f"crashed: {msg[:160]}" if c["outcome"] == "crashed" else msg[:160]
    first = msg.strip().splitlines()[0] if msg.strip() else "(no message)"
    return OTHER, first[:200]


def short(detail):
    """The detail without goal-specific names, for grouping."""
    d = re.sub(r"`[^`]*`", "`…`", detail)
    d = re.sub(r" \(witness .*", "", re.sub(r"\b(body of|root|function) \S+", r"\1 …", d))
    d = re.sub(r"\b\d[\d,]*(?:\.\d+)?\b", "N", d)
    return d[:160]


def kernel_first(w, every, measured, run, label, kfirst):
    """The section on certified_decide with Lean's kernel decision first: what each method proves, the
    changes in coverage, the route of each proof and the goals not proved."""
    def proved(g, m):
        return run(g, m)["outcome"] == "proved"

    names = {"native": "`native_decide`", "kernel": "`decide +kernel`",
             "fix": f"`certified_decide` before, from C code only (`{label['fix']}`)",
             "now": f"`certified_decide` now (`{label['now']}`)"}
    w("## certified_decide with Lean's kernel decision first\n")
    w(f"Commit {kfirst.get('commit')} (results-kfirst.json). `certified_decide` tries Lean's kernel "
      "decision, the proof of `decide +kernel`, with `certified.kernelShare` set to 10 percent of `maxHeartbeats`, then its two routes "
      "from C code with the budgets that they had, and then the kernel decision with all of "
      "`maxHeartbeats` when it had stopped at its limit. Every proof uses only `propext`, "
      "`Classical.choice` and `Quot.sound`. The new runs used one goal per "
      "36 GB job. Each row records its processor in `cpu`. The timing comparisons below use only the "
      "earlier runs.\n")
    processors = collections.Counter(run(g, "now").get("cpu", kfirst.get("cpu")) for g in every)
    for cpu, count in processors.items():
        if cpu:
            w(f"- {count} goals on {cpu}")
    w(f"\n| method | proved, of {len(measured)} | proved, of all {len(every)} measured | CPU time / native, "
      "median | CPU time / native, p90 |")
    w("|---|---|---|---|---|")
    for m, name in names.items():
        q = {} if m == "now" else quantiles(
            [us_of(run(g, m)) / max(1, us_of(run(g, "native"))) for g in measured
             if proved(g, m) and proved(g, "native")]) or {}
        n = sum(proved(g, m) for g in measured)
        w(f"| {name} | {n} ({pct(n, len(measured))}) | {sum(proved(g, m) for g in every)} | "
          f"{fmt_ratio(q.get('median'))} | {fmt_ratio(q.get('p90'))} |")
    for m, baseline in (("certified", "results.json"), ("fix", "results-after.json")):
        if not all(run(g, m) for g in measured):
            continue
        gained = sorted(g["id"] for g in measured if proved(g, "now") and not proved(g, m))
        lost = sorted(g["id"] for g in measured if proved(g, m) and not proved(g, "now"))
        w(f"\nAgainst `{baseline}` under the files' original options, `certified_decide` gained "
          f"{len(gained)} goals and lost {len(lost)}.\n")
        if m == "fix" and not lost:
            continue
        for change, ids in (("Gained", gained), ("Lost", lost)):
            for goal in ids:
                w(f"- {change} `{goal}`")
    routes = {"decide": "Lean's kernel decision (no claim about C code)", "run": "the run route",
              "kernel": "the kernel route"}
    by_route = {r: sorted(g["id"] for g in measured if proved(g, "now") and run(g, "now")["route"] == r)
                for r in routes}
    w("\nThe table below gives the route of each proof, read from its proof term.\n")
    for r, name in routes.items():
        w(f"- {name}: {len(by_route[r])}"
          + (f" ({', '.join(by_route[r])})" if by_route[r] and r != "decide" else "") + ".")
    w(f"\nThe remaining {sum(not proved(g, 'now') for g in measured)} goals have no proof in this run.\n")


def symbolic_comparison(w, measured, run, symbolic):
    """Compare the same goals at the original limits, keeping C and source proofs separate."""
    rows = {r["id"]: r for r in symbolic.get("results", [])
            if r["method"] == "certified" and not r["unlimited"]}
    common = [g for g in measured if g["id"] in rows and run(g, "now")]
    if not common:
        return
    before = {g["id"] for g in common if run(g, "now")["outcome"] == "proved"}
    proved = {g["id"] for g in common if rows[g["id"]]["outcome"] == "proved"}
    routes = collections.Counter(rows[i]["route"] for i in proved)
    w("## Symbolic fallback\n")
    w(f"Commit {symbolic['commit']} (results-symbolic.json) measured {len(rows)} goals. "
      f"On the eligible goals shared with results-kfirst.json, `certified_decide` proved "
      f"{len(proved)} of {len(common)} goals ({pct(len(proved), len(common))}) at the files' "
      f"original limits. It gained {len(proved - before)} "
      f"and lost {len(before - proved)}.\n")
    w(f"Source proofs came from direct kernel reduction ({routes['decide']}) and symbolic "
      f"evaluation ({routes['symbolic']}). Proofs from certified C used the run route "
      f"({routes['run']}) and the kernel route ({routes['kernel']}). "
      "When direct reduction gets stuck, the tactic tries symbolic evaluation with the unused "
      "decision budget after the C routes fail.\n")


def main(sources, corpus, results, table, sample, args, after=None, native=None, final_tree=None,
         kfirst=None, symbolic=None):
    goals = {g["id"]: g for g in corpus.get("goals", [])}
    runs = {(r["id"], r["method"], r["unlimited"]): r for r in results.get("results", [])}
    # `certified_decide +native` (method certified-native), measured on another checkout on some of the goals.
    for r in (native or {}).get("results", []):
        runs[(r["id"], r["method"], r["unlimited"])] = r
    # The checkout with the fix as a method of its own, `fix`. Its reruns without limits stand for the
    # base checkout too where that has none: at maxHeartbeats 0 the fix changes nothing.
    for r in (after or {}).get("results", []):
        if r["method"] == "certified":
            runs[(r["id"], "fix", r["unlimited"])] = r
            if r["unlimited"]:
                runs.setdefault((r["id"], "certified", True), r)
    # The checkout that tries Lean's kernel decision first, as a method of its own, `now`.
    for r in (kfirst or {}).get("results", []):
        if r["method"] == "certified" and not r["unlimited"]:
            runs[(r["id"], "now", False)] = r
    methods = ["native", "kernel", "certified"] + [n for n in ("fix", "now")
                                                   if any(m == n for _, m, _ in runs)]
    certifieds = [m for m in methods if m not in ("native", "kernel")]
    label = {"native": "native", "kernel": "kernel", "certified": "certified", "fix": "certified, fix",
             "now": "certified, kernel first", "certified-native": "certified +native"}
    base_only = [g for g in goals.values()
                 if all((g["id"], m, False) in runs for m in ("native", "kernel", "certified"))]
    every = [g for g in base_only if all((g["id"], m, False) in runs for m in methods)]
    measured = [g for g in every if g["id"] not in UNPROVABLE]
    base_only = [g for g in base_only if g["id"] not in UNPROVABLE]
    out = []
    w = out.append

    def run(g, m, unlimited=False):
        return runs.get((g["id"], m, unlimited))

    def final(g, m):
        """The run without limits when the run under the file's options hit a limit."""
        r = run(g, m)
        u = run(g, m, True)
        return u if r and r["outcome"] != "proved" and u else r

    w("# The native_decide benchmark: results\n")
    w(f"The earlier runs measured tree {results.get('tree')} (commit {results.get('commit')}) on {results.get('cpu')}, "
      f"{results.get('cores')} hardware threads"
      + (f"; the column `{label['fix']}` is certified_decide on tree {after.get('tree')} (commit "
         f"{after.get('commit')}), which gives each synchronous kernel check a heartbeat count of its "
         "own" if "fix" in methods else "") + ". Each goal is measured in its own Lean process, at most "
      "two at once, with a 36 GB memory cap and LEAN_NUM_THREADS=6; the runs recorded here ran at "
      "nice 5, in scopes of CPU weight 100 and, in the later runs, 300, where the runner now uses "
      "nice 19 and the default weight (100), which change the wall clock of a run more than its CPU "
      "time. The imports and the "
      "file before the goal are not timed. A time is that of the tactic plus the kernel check of its "
      "proof as a theorem, in CPU time: of the measuring thread (µs), or of the process with its "
      "threads and child processes (10 ms ticks) when that is larger. CPU time is used because the "
      "jobs of the box share a quota of 7 cores, so that a run got between a fifth and all of a core "
      "depending on the other jobs; wall-clock times are in results.json. A goal is stopped when it "
      "has used 600 s of CPU time, or 2400 s of wall clock, since it started. Lean runs with "
      "`Elab.async` off, and the goal starts from a heartbeat count of zero, as a proof that Lean "
      "elaborates in a task of its own does; the elaboration's limit is measured from the tactic's "
      "start either way, and the kernel's limit counts its steps on a counter of its own, which "
      "`addDecl` restarts for each check. The first run of each "
      "method uses the options of the source file; a run that hits a heartbeat or recursion limit may "
      "be repeated with `maxHeartbeats 0` and `maxRecDepth 100000`, under the same caps"
      + ("; for certified_decide these reruns are of the checkout with the fix, and stand for both "
         "columns, since at `maxHeartbeats 0` the fix changes nothing" if "fix" in methods else "")
      + ". A run that the kernel's OOM killer stops at the memory cap is recorded as such, with its "
      "peak; a run that something outside the runner killed is repeated (results-rerun.json).\n")

    unprovable = sorted(g["id"] for g in every if g["id"] in UNPROVABLE)
    if unprovable:
        w("## Goals that no proof reaches\n")
        w(f"Lean 4.37.0 has no proof of these {len(unprovable)} of the {len(every)} measured goals. They are "
          f"in no count and no percentage below, which are over the other {len(measured)}. A goal that is "
          "only hard, or that stops at a limit, is not one of them.\n")
        for i in unprovable:
            w(f"- {i}: {UNPROVABLE[i]}.")
        w("")
    if "now" in methods:
        if symbolic:
            symbolic_comparison(w, measured, run, symbolic)
        kernel_first(w, every, measured, run, label, kfirst)

    # The corpus.
    projects = sources.get("projects", [])
    files = corpus.get("files", [])
    w("## Corpus\n")
    looked = sample.get("looked", [])
    if looked:
        reasons = collections.Counter()
        for x in looked:
            if not x["taken"]:
                r = x.get("reason") or ""
                reasons["clone failed" if r.startswith(("clone", "checkout")) else
                        "no use in code (only in comments or strings)" if r.startswith("no native") else
                        "no file with uses has imports available on Lean 4.37.0" if r.startswith("no file")
                        else r] += 1
        w(f"GitHub: the first 1000 results of code search for `native_decide` in Lean files come from "
          f"{len(sample.get('order', []))} repositories (without leanprover/lean4 and "
          f"leanprover-community/mathlib4, taken whole). In a random order (seed {sample.get('seed')}), "
          f"{len(looked)} were looked at until {sum(x['taken'] for x in looked)} were taken; skipped: "
          + "; ".join(f"{n} {r}" for r, n in reasons.most_common()) + ". Of a taken repository, at "
          f"most {sample.get('files_per_repo')} files with uses are chosen at random, and every use of a "
          "chosen file is in the corpus.\n")
    by_project = collections.defaultdict(list)
    for g in goals.values():
        by_project[g["project"]].append(g)
    w("| project | commit | selection | files scanned / chosen | uses | goals native_decide proves |")
    w("|---|---|---|---|---|---|")
    for p in projects:
        pf = [f for f in files if f["project"] == p["name"]]
        scanned = [f for f in pf if f["outcome"] == "scanned"]
        uses = sum(f["uses"] for f in scanned)
        w(f"| {p['name']} | {p['commit'][:10]} | {p.get('selection', '')} | {len(scanned)} / "
          f"{len(p['files'])} | {uses} | {len(by_project.get(p['name'], []))} |")
    skipped = [f for f in files if f["outcome"] != "scanned"]
    if skipped:
        w("\nFiles not scanned:\n")
        for f in skipped:
            w(f"- {f['project']}/{f['file']}: {one_line(f.get('reason') or '-')[:300]}")
    unproved = [f for f in files if f["outcome"] == "scanned" and f.get("proved", 0) < f.get("invocations", 0)]
    if unproved:
        w("\nScanned files where native_decide did not prove every invocation (those invocations are not "
          "goals of the corpus: tests that expect failure, or errors under Lean 4.37.0):\n")
        for f in unproved:
            w(f"- {f['project']}/{f['file']}: {f['proved']} of {f['invocations']} invocations proved; "
              f"first error: {one_line(f.get('first_error') or '-')[:160]}")
    chosen = sorted(measured_goals(list(goals.values())), key=measure_order)
    prefix = {g["id"] for g in chosen[:len(every)]} == {g["id"] for g in every}
    statements = {g["statement"] for g in goals.values()}
    uses_all = {(g["project"], g["file"], g["occ"]) for g in goals.values()}
    w(f"\n{len(goals)} goals from {len(uses_all)} uses in {len({(g['project'], g['file']) for g in goals.values()})} "
      f"files of {len(by_project)} projects; {len(statements)} distinct statements. Measured: every "
      f"goal of a use that makes at most {MAX_PER_USE} goals, else {MAX_PER_USE} of them at random "
      f"(seeded by the use), then of a file every goal so chosen when there are at most {MAX_PER_FILE}, "
      f"else {MAX_PER_FILE} of them at random (seeded by the file). The goals are measured in a seeded "
      f"order, in which the place of a goal is a hash of its name; {len(every)} goals have runs of "
      f"every method ({len(measured)} without the {len(unprovable)} that no proof reaches)"
      + (f" ({len(base_only) - len(measured)} more have runs of the first three only and are left out "
         "until the fix is measured on them too)" if len(base_only) > len(measured) else "")
      + f", {'exactly' if prefix else 'not'} the first {len(every)} goals of that order over the "
      f"{len(chosen)} chosen. The corpus was not fixed before the measurement: it grew while the "
      "measurement ran (" + ", ".join(f"{n} goals at commit {c}" for c, n in GROWTH)
      + "), and it is a selection (the GitHub repositories in a seeded order, the named projects by "
      "name, and only files whose imports resolve on Lean 4.37.0), not a sample of every use.\n")

    if not measured:
        table.write_text("\n".join(out) + "\n")
        return

    # Outcomes.
    N = len(measured)
    w("## Outcomes\n")
    if "now" in methods:
        w("The kernel-first measurements use only the original file options. There are no unlimited reruns for this column.\n")
    w("| method | proved | failed | of which at a limit | stopped at the time cap | "
      "stopped at the memory cap | crashed | proved, without limits too |")
    w("|---|---|---|---|---|---|---|---|")
    for m in methods:
        c = collections.Counter(run(g, m)["outcome"] for g in measured)
        lim = sum(hit_limit(run(g, m)) for g in measured)
        fin = sum(final(g, m)["outcome"] == "proved" for g in measured)
        w(f"| {label[m]} | {c['proved']} ({pct(c['proved'], N)}) | {c['failed']} | {lim} | {c['timeout']} | "
          f"{c['memory']} | {c['crashed']} | {fin} ({pct(fin, N)}) |")
    for m in certifieds:
        routes = collections.Counter(run(g, m).get("route") for g in measured
                                     if run(g, m)["outcome"] == "proved")
        w(f"\n{label[m]}: routes of the proofs: "
          + (f"{routes['decide']} Lean's kernel decision, " if routes.get("decide") else "")
          + f"{routes.get('run', 0)} run route (Lean source → C claim of the "
          f"decision function and a checked run of its C code), {routes.get('kernel', 0)} kernel route "
          "(the kernel evaluates the decision in the certificate of `decide p`)"
          + (f", {routes['other']} other" if routes.get("other") else "") + ".")
    w("")

    def proved(g, m, unlimited_too=False):
        r = final(g, m) if unlimited_too else run(g, m)
        return r is not None and r["outcome"] == "proved"

    w("## certified_decide against decide +kernel\n")
    for m in certifieds:
        for how, u in (("under the file's options", False), ("without limits where a limit was hit", True)):
            if m == "now" and u:
                continue  # No unlimited runs for this checkout.
            both = sum(proved(g, m, u) and proved(g, "kernel", u) for g in measured)
            conly = [g for g in measured if proved(g, m, u) and not proved(g, "kernel", u)]
            konly = [g for g in measured if proved(g, "kernel", u) and not proved(g, m, u)]
            w(f"- {label[m]}, {how}: both prove {both}; only {label[m]} {len(conly)}"
              + (f" ({', '.join(g['id'] for g in conly)})" if conly else "")
              + f"; only kernel {len(konly)}; neither {N - both - len(conly) - len(konly)}.")
    w("")

    # Weightings.
    w("## Weightings\n")
    uses = collections.defaultdict(list)
    for g in measured:
        uses[(g["project"], g["file"], g["occ"])].append(g)
    per_project = collections.defaultdict(list)
    for g in measured:
        per_project[g["project"]].append(g)
    distinct = collections.defaultdict(list)
    for g in measured:
        distinct[g["statement"]].append(g)
    w("| method | per goal | per use (every goal of the use) | per distinct statement | mean over projects |")
    w("|---|---|---|---|---|")
    for m in methods:
        pg = sum(proved(g, m) for g in measured)
        pu = sum(all(proved(g, m) for g in gs) for gs in uses.values())
        ps = sum(all(proved(g, m) for g in gs) for gs in distinct.values())
        mp = statistics.mean(sum(proved(g, m) for g in gs) / len(gs) for gs in per_project.values())
        w(f"| {label[m]} | {pg}/{N} ({pct(pg, N)}) | {pu}/{len(uses)} ({pct(pu, len(uses))}) | "
          f"{ps}/{len(distinct)} ({pct(ps, len(distinct))}) | {100 * mp:.0f}% |")
    w("")

    # Only the earlier runs share a machine.
    timed = [m for m in certifieds if m != "now"]
    pairs = [(c, "native") for c in timed] + [("kernel", "native")] + \
        [(c, "kernel") for c in timed] + ([("fix", "certified")] if "fix" in methods else [])
    w("## Times for the earlier runs\n")
    for title, time in (("Ratios of CPU times over the goals that both methods prove under the file's "
                         "options (a time under 1 µs counts as 1 µs).", us_of),
                        ("The same ratios in wall-clock time:", wall_us)):
        w(f"{title}\n")
        w("| ratio | goals | min | p10 | p25 | median | p75 | p90 | max |")
        w("|---|---|---|---|---|---|---|---|---|")
        for a, b in pairs:
            q = quantiles([time(run(g, a)) / max(1, time(run(g, b))) for g in measured
                           if proved(g, a) and proved(g, b)])
            if q:
                w(f"| {label[a]} / {label[b]} | {q['n']} | " + " | ".join(
                    fmt_ratio(q[k]) for k in ("min", "p10", "p25", "median", "p75", "p90", "max")) + " |")
        w("")
    w("| CPU time of the proved goals | goals | min | p25 | median | p75 | max | total |")
    w("|---|---|---|---|---|---|---|---|")
    for m in methods:
        if m == "now":
            continue
        xs = [us_of(run(g, m)) for g in measured if proved(g, m)]
        q = quantiles(xs)
        if q:
            w(f"| {label[m]} | {q['n']} | " + " | ".join(seconds(q[k]) for k in
                                                       ("min", "p25", "median", "p75", "max"))
              + f" | {seconds(sum(xs))} |")
    w("")

    # Failure classes, of the base checkout and of the checkout with the fix.
    fails = {}
    for m in certifieds:
        fails[m] = []
        for g in measured:
            c = run(g, m)
            if c["outcome"] != "proved":
                cls, detail = classify(c, run(g, m, True), run(g, "fix") if m == "certified" else None,
                                       run(g, "kernel"))
                fails[m].append((g, cls, detail))
    w("## Failure classes of certified_decide\n")
    w("IMPOSSIBLE: the proposition is false (decide +kernel proves its negation), or its decision "
      "needs the value of a partial or opaque definition, which the kernel cannot unfold and of which "
      "Lean's logic states nothing the decision can use. A run of decide +kernel that gets stuck does "
      "not make a goal IMPOSSIBLE: Lean test 1921 gets stuck at the word size, of which the logic states "
      "that it is 32 or 64, and the test proves it. At a limit: the run stopped at a limit of Lean (each "
      "such run names it: every heartbeat limit here is the elaboration's, none the kernel's; the "
      "kernel's recursion depth), or "
      "at the 600 s CPU cap. A failure at a limit is classed by its rerun without limits when there is "
      "one: at a limit when that is proved (it gives how far off the limit was) or stopped at the cap, "
      "else the class of its failure. Unsupported construct: certify rejects the decision function or "
      "states no Lean source → C claim of it, with its reason. The classes are read from the messages.\n")
    w("| class | " + " | ".join(f"{label[m]}: goals, uses, projects" for m in certifieds) + " |")
    w("|---|" + "---|" * len(certifieds))
    classes = collections.Counter(cls for m in certifieds for _, cls, _ in fails[m])
    for cls, _ in classes.most_common():
        cells = []
        for m in certifieds:
            gs = [g for g, c, _ in fails[m] if c == cls]
            cells.append(f"{len(gs)}, {len({(g['project'], g['file'], g['occ']) for g in gs})}, "
                         f"{len({g['project'] for g in gs})}")
        w(f"| {cls} | " + " | ".join(cells) + " |")
    w("| (not proved) | " + " | ".join(f"{len(fails[m])} of {N}" for m in certifieds) + " |")
    for m in certifieds:
        for cls, _ in collections.Counter(cls for _, cls, _ in fails[m]).most_common():
            w(f"\n### {label[m]}: {cls}\n")
            details = collections.Counter(short(d) for _, c, d in fails[m] if c == cls)
            for d, n in details.most_common():
                examples = [g["id"] for g, c, dd in fails[m] if c == cls and short(dd) == d][:3]
                w(f"- {n}: {d} (e.g. {', '.join(examples)})")
    w("")

    if "fix" in methods:
        w("## certified_decide before and after the fix\n")
        flips = collections.Counter((outcome(run(g, "certified")), outcome(run(g, "fix"))) for g in measured)
        w("| before | after | goals |")
        w("|---|---|---|")
        for (b, a), n in sorted(flips.items()):
            w(f"| {b} | {a} | {n} |")
        now = [g for g in measured if proved(g, "fix")]
        w(f"\nProved after: {len(now)} of {N} (before: {sum(proved(g, 'certified') for g in measured)}); "
          f"of those, decide +kernel proves {sum(proved(g, 'kernel') for g in now)}.\n")
        q = quantiles([us_of(run(g, "fix")) / max(1, us_of(run(g, "certified"))) for g in measured
                       if proved(g, "fix") and proved(g, "certified")])
        if q:
            w(f"- CPU time after / before, on the goals proved before: {q['n']} goals, median "
              f"{fmt_ratio(q['median'])}, p10 {fmt_ratio(q['p10'])}, p90 {fmt_ratio(q['p90'])}, max "
              f"{fmt_ratio(q['max'])}.\n")
        changed = [g for g in measured if outcome(run(g, "certified")) != outcome(run(g, "fix"))]
        if changed:
            w("Goals whose outcome changed:\n")
            w("| goal | before | after | after, message |")
            w("|---|---|---|---|")
            for g in sorted(changed, key=lambda g: g["id"]):
                b, a = run(g, "certified"), run(g, "fix")
                msg = "" if a["outcome"] == "proved" else one_line(a.get("message") or "")[:120]
                w(f"| {g['id']} | {seconds(us_of(b)) if b['outcome'] == 'proved' else outcome(b)} | "
                  f"{seconds(us_of(a)) if a['outcome'] == 'proved' else outcome(a)} | {msg} |")
            w("")

    # certified_decide on the final form of the fix, on the goals it was run on.
    finals = {r["id"]: r for r in (final_tree or {}).get("results", [])
              if r["method"] == "certified" and not r["unlimited"]}
    again = [g for g in measured if g["id"] in finals]
    if again:
        w("## certified_decide on the final form of the fix\n")
        fix_proved = sum(proved(g, "fix") for g in measured)
        w(f"Tree {final_tree.get('tree')} (commit {final_tree.get('commit')}), on {len(again)} goals "
          f"(results-final.json), against the column `fix`. These {len(again)} goals are the only ones run "
          f"on this tree: the column `fix` ({fix_proved} of {len(measured)} proved) is measured on the tree "
          "of the column, not on this one.\n")
        w("| fix | final | goals |")
        w("|---|---|---|")
        for (b, a), n in sorted(collections.Counter(
                (outcome(run(g, "fix")), outcome(finals[g["id"]])) for g in again).items()):
            w(f"| {b} | {a} | {n} |")
        q = quantiles([us_of(finals[g["id"]]) / max(1, us_of(run(g, "fix"))) for g in again
                       if proved(g, "fix") and finals[g["id"]]["outcome"] == "proved"])
        if q:
            w(f"\n- CPU time final / fix, on the goals both prove: {q['n']} goals, median "
              f"{fmt_ratio(q['median'])}, p10 {fmt_ratio(q['p10'])}, p90 {fmt_ratio(q['p90'])}, min "
              f"{fmt_ratio(q['min'])}, max {fmt_ratio(q['max'])}.")
        moved = [g for g in again if outcome(run(g, "fix")) != outcome(finals[g["id"]])]
        if moved:
            w("\n| goal | fix | final | final, message |")
            w("|---|---|---|---|")
            for g in sorted(moved, key=lambda g: g["id"]):
                b, a = run(g, "fix"), finals[g["id"]]
                msg = "" if a["outcome"] == "proved" else one_line(a.get("message") or "")[:120]
                w(f"| {g['id']} | {seconds(us_of(b)) if b['outcome'] == 'proved' else outcome(b)} | "
                  f"{seconds(us_of(a)) if a['outcome'] == 'proved' else outcome(a)} | {msg} |")
        w("")

    # certified_decide +native, on the goals that the other checkout measured.
    on = [g for g in measured if run(g, "certified-native")]
    if on:
        w("## certified_decide +native\n")
        w(f"Measured on another checkout, tree {native.get('tree')} (commit {native.get('commit')}), with a "
          "copy of this runner that adds the method `certified-native` (`certified_decide +native`, its "
          "goal file importing CertiLeanAsm.Native), on the same goals, under the same caps, in a "
          f"measurement slot of its own: {len(on)} of the {N} goals. A proof of this method rests on "
          "one axiom besides the three, `<root>.native.observed`: that the compiled code of the decision "
          "function, run, returned what was observed. Its route is `native`.\n")
        w("| method, on these goals | proved | failed | of which at a limit | stopped at the time cap | "
          "stopped at the memory cap | crashed |")
        w("|---|---|---|---|---|---|---|")
        for m in ["native", "kernel"] + certifieds + ["certified-native"]:
            c = collections.Counter(run(g, m)["outcome"] for g in on)
            w(f"| {label[m]} | {c['proved']} ({pct(c['proved'], len(on))}) | {c['failed']} | "
              f"{sum(hit_limit(run(g, m)) for g in on)} | {c['timeout']} | {c['memory']} | "
              f"{c['crashed']} |")
        konly = [g for g in on if proved(g, "certified-native") and not proved(g, "kernel", True)]
        conly = [g for g in on if proved(g, "certified-native")
                 and not any(proved(g, m) for m in certifieds)]
        w(f"\nOf the goals it proves, decide +kernel does not prove {len(konly)} (with reruns without "
          f"limits)" + (f" ({', '.join(g['id'] for g in konly)})" if konly else "")
          + f", and certified_decide does not prove {len(conly)}"
          + (f" ({', '.join(g['id'] for g in conly)})" if conly else "") + ".\n")
        w("| ratio of CPU times | goals | min | p10 | median | p90 | max |")
        w("|---|---|---|---|---|---|---|")
        for b in ["native", "kernel"] + timed:
            q = quantiles([us_of(run(g, "certified-native")) / max(1, us_of(run(g, b))) for g in on
                           if proved(g, "certified-native") and proved(g, b)])
            if q:
                w(f"| {label['certified-native']} / {label[b]} | {q['n']} | " + " | ".join(
                    fmt_ratio(q[k]) for k in ("min", "p10", "median", "p90", "max")) + " |")
        nfails = [(g,) + classify(run(g, "certified-native"), run(g, "certified-native", True), None,
                                  run(g, "kernel"))
                  for g in on if not proved(g, "certified-native")]
        fails["certified-native"] = nfails
        w("\n| class of the failures | goals |")
        w("|---|---|")
        for cls, n in collections.Counter(cls for _, cls, _ in nfails).most_common():
            w(f"| {cls} | {n} |")
        for cls, _ in collections.Counter(cls for _, cls, _ in nfails).most_common():
            w(f"\n{cls}:\n")
            details = collections.Counter(short(d) for _, c, d in nfails if c == cls)
            for d, n in details.most_common():
                examples = [g["id"] for g, c, dd in nfails if c == cls and short(dd) == d][:3]
                w(f"- {n}: {d} (e.g. {', '.join(examples)})")
        w("")

    # Per project.
    w("## Per project\n")
    w("| project | goals | " + " | ".join(label[m] for m in methods) + " | "
      + " | ".join(f"{label[m]}, run route" for m in certifieds) + " |")
    w("|---|---|" + "---|" * (len(methods) + len(certifieds)))
    for p, gs in sorted(per_project.items()):
        cells = [f"{sum(proved(g, m) for g in gs)}" for m in methods] + \
            [f"{sum(proved(g, m) and run(g, m).get('route') == 'run' for g in gs)}" for m in certifieds]
        w(f"| {p} | {len(gs)} | " + " | ".join(cells) + " |")
    w("")

    # Every goal.
    w("## Goals\n")
    w("Times are CPU times; a run that hit a limit shows its rerun without limits when there is one; "
      "`-` is a goal without a run of that method.\n")
    shown = methods + (["certified-native"] if on else [])
    classed = certifieds + (["certified-native"] if on else [])
    w("| goal | line | " + " | ".join(label[m] for m in shown) + " | "
      + " | ".join(f"{label[m]}: route or class" for m in classed) + " |")
    w("|---|---|" + "---|" * (len(shown) + len(classed)))
    fail_of = {(m, g["id"]): (cls, d) for m in classed for g, cls, d in fails[m]}

    def cell(r):
        if r is None:
            return "-"
        return seconds(us_of(r)) if r["outcome"] == "proved" else outcome(r)

    def why(g, m):
        cls = fail_of.get((m, g["id"]))
        return f"{cls[0]}: {cls[1][:160]}" if cls else (run(g, m) or {}).get("route") or ""

    for g in sorted(measured, key=lambda g: g["id"]):
        w(f"| {g['id']} | {g['line']} | " + " | ".join(outcome(run(g, m)) if m == "now" else cell(final(g, m)) for m in shown) + " | "
          + " | ".join(why(g, m) for m in classed) + " |")
    table.write_text("\n".join(out) + "\n")
    print(f"wrote {table}")
