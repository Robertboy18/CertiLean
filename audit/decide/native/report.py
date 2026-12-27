"""The report of `python3 run.py report`: results.md from the results files of run.py. A goal counts for a
method when the method was run on it. The goals that are false for their Lean definitions, or for which we know of no
proof in Lean 4.37.0 (`no_proof` of goals.json, `impossible` in ../corpus.json), are listed with the reason and count nowhere."""

import collections
import math
import re
import statistics

from run import ALLOWED, CAP, GROUPS, LEANS, MAX_PER_FILE, MAX_PER_USE, METHODS, OTHERS, foreign_axioms

LEAN, MATHLIB = "lean4", "mathlib4"  # the projects whose goals are Lean's and Mathlib's own tests
ROUTES = {"decide": "direct check", "symbolic": "symbolic evaluation", "rewriting": "rewriting",
          "root": "C, root route", "run": "C, run route"}
OURS = tuple(m for m in METHODS if m not in LEANS)  # the methods that record a route


def proved(r):
    return r is not None and r["outcome"] == "proved"


def cpu(r):
    """The CPU seconds of a run: of the measuring thread, or of the process with its threads and child
    processes (in ticks of 10 ms) when that is more. A stopped run has those of its scope since the start."""
    if r.get("thread_cpu_us") is None:
        return r.get("goal_cpu_seconds") or 0
    return max(r["thread_cpu_us"] / 1e6, (r.get("cpu_ms") or 0) / 1000)


def number(x):
    return f"{x:,.0f}" if x >= 100 else f"{x:.1f}" if x >= 1 else f"{x:.3f}"


def bound(x):
    """`number`, rounded up."""
    unit = 1 if x >= 100 else 10 if x >= 1 else 1000
    return number(math.ceil(round(x * unit, 6)) / unit)


def least(x):
    """`number`, rounded down."""
    unit = 1 if x >= 100 else 10 if x >= 1 else 1000
    return number(math.floor(round(x * unit, 6)) / unit)


def spread(xs):
    """The least values that half of `xs`, nine in ten and all of them do not exceed."""
    xs = sorted(xs)
    return [xs[math.ceil(len(xs) * share / 10) - 1] for share in (5, 9, 10)]


def one_line(text, size=200):
    text = re.sub(r"\s+", " ", text or "").strip().replace("|", "\\|")
    return text if len(text) <= size else text[:size] + "…"


def what_stopped(message):
    """What stopped a run, on one line: of a failure of `certified_decide`, its line for each attempt, without the
    proposition."""
    message = (message or "").replace("<SymM default value>", "ended without a message")
    lines = re.findall(r"^  (?:direct check|symbolic evaluation|rewriting|C(?:, [a-z ]+)?): .*(?:\n    .*)*", message or "", re.M)
    return "; ".join(one_line(x, 160) for x in lines) or one_line(message)


def row(*cells):
    return "| " + " | ".join(map(str, cells)) + " |"


def head(*cells):
    """A header row whose first cell is text and the others numbers."""
    return row(*cells) + "\n" + "| --- |" + " ---: |" * (len(cells) - 1)


def without_proof(listed, controls):
    """The goals that are false or have no known proof in Lean 4.37.0, with the reason."""
    return dict(listed["no_proof"], **{g["id"]: g["reason"] for g in controls if g["expected"] == "impossible"})


def refuted(r):
    """Whether the tactic proved the negation of the goal."""
    return "the proposition is false" in (r["message"] or "")


def problems(files, others, public, controls, no_proof=()):
    """What is wrong with the stored rows: a goal without a row, a proof by an unknown route, with an axiom that
    its method may not use or without its CPU time, a proof in Lean of a goal in `no_proof`, a false goal that is
    not there, and a control that ends otherwise than ../corpus.json expects. `others` are the files of `OTHERS`,
    which need no row for every goal."""
    runs, out = runs_of(files), []
    for m, rows in runs.items():
        out += [f"{METHODS[m][0]}: no row for {i}" for i in [*public, *(g["id"] for g in controls)] if i not in rows]
        out += [f"{METHODS[m][0]}: {i} has the unknown route {r['route']}"
                for i, r in rows.items() if m in OURS and proved(r) and r["route"] not in ROUTES]
    for m, rows in {**runs, **runs_of(others)}.items():
        for i, r in rows.items():
            if proved(r) and foreign_axioms(r):
                out.append(f"{ {**METHODS, **OTHERS}[m][0]}: the proof of {i} uses {', '.join(foreign_axioms(r))}")
            if i in no_proof and proved(r) and set(r["axioms"]) <= ALLOWED:
                out.append(f"{ {**METHODS, **OTHERS}[m][0]}: {i} is proved, and goals.json says that it has no proof")
            if i not in no_proof and refuted(r):
                out.append(f"{ {**METHODS, **OTHERS}[m][0]}: {i} is false and counts")
            if proved(r) and not r.get("thread_cpu_us"):
                out.append(f"{ {**METHODS, **OTHERS}[m][0]}: no CPU time for the proof of {i}")
    for g in controls:
        r = runs["certified"].get(g["id"])
        if r and proved(r) != (g["expected"] == "proved"):
            out.append(f"{g['id']}: expected {g['expected']}, the run is {r['outcome']}")
    return out


def lost(before, now):
    """The goals that a method proves in the results files `before` and not in `now`."""
    before, now = runs_of(before), runs_of(now)
    return [f"{METHODS[m][1]}: {i} was proved, now {now[m][i]['outcome'] if i in now[m] else 'without a row'}"
            for m, rows in before.items() for i, r in rows.items() if proved(r) and not proved(now[m].get(i))]


def also_controls(corpus, controls):
    """The goals of corpus.json that are controls too: the same line of the same test file of Lean."""
    lines = {(f"tests/elab/{g['file']}.lean", g["line"]) for g in controls}
    return {g["id"] for g in corpus["goals"] if g["project"] == LEAN and (g["file"], g["line"]) in lines}


def repeats(listed, corpus, controls):
    """The goals of the last group with the statement of a control or of a goal of an earlier group, as Lean prints it.
    corpus.json has the printed statement of a control too, since every control is a goal there (`also_controls`). A
    goal of the last group that is a control itself is among them."""
    statement = {g["id"]: " ".join(g["statement"].split()) for g in corpus["goals"]}
    used = {statement[i] for i in [*(i for k in GROUPS[:-1] for i in listed[k]), *also_controls(corpus, controls)]}
    return {i for i in listed[GROUPS[-1]] if statement[i] in used}


def never_used(listed, corpus, controls):
    """The goals that were not used to develop the tactic: those of the last group that are no control and repeat no
    earlier goal."""
    known = repeats(listed, corpus, controls)
    return [i for i in listed[GROUPS[-1]] if i not in known]


def used_files(listed, corpus, controls):
    """The public goals whose file also has a control or a goal of an earlier group."""
    file = {g["id"]: (g["project"], g["file"]) for g in corpus["goals"]}
    used = {file[i] for k in GROUPS[:-1] for i in listed[k]} | {(LEAN, f"tests/elab/{g['file']}.lean") for g in controls}
    return {i for i, f in file.items() if f in used}


def groups_of(listed, corpus, controls):
    """The goals of each group of the tables, without those that are false or have no known proof."""
    never, project = without_proof(listed, controls), {g["id"]: g["project"] for g in corpus["goals"]}
    first, later = listed[GROUPS[0]], [i for k in GROUPS[1:] for i in listed[k]]
    fresh = never_used(listed, corpus, controls)
    groups = {"Public goals": first + later,
              f"First {len(first)} public goals": first,
              "of these, outside Lean and Mathlib": [i for i in first if project[i] not in (LEAN, MATHLIB)],
              f"The other {len(later)} public goals": later,
              f"of these, {len(fresh)} never used to develop the tactic": fresh,
              "Lean's own tests": [g["id"] for g in controls]}
    return {name: [i for i in ids if i not in never] for name, ids in groups.items()}


def proved_rows(runs, methods, groups):
    """The rows of the table "Goals proved": the goals of each group that a method proves, of those it ran on."""
    out = [head("Goals", *(f"`{METHODS[m][1]}`" for m in methods))]
    for name, ids in groups.items():
        cells = [[runs[m][i] for i in ids if i in runs[m]] for m in methods]
        out.append(row(name, *(f"{sum(map(proved, rs))} / {len(rs)}" if rs else "-" for rs in cells)))
    return out


def runs_of(files):
    return {m: {r["id"]: r for r in f.get("results", [])} for m, f in files.items()}


def measured_code(file):
    """The code that a results file measured: the date, the hash (`run.py code`) and the number of goals."""
    if "code" not in file:
        return "Lean 4.37.0"
    count = collections.Counter(r["code"] for r in file["results"])
    return "; ".join(f"{date}, `{code}` ({count[code]} goals)" for code, date in file["code"].items() if count[code])


def in_both(public, corpus, controls):
    """The controls that are the same line of the same file as one of the public goals `public`."""
    lines = {(g["file"], g["line"]) for g in corpus["goals"] if g["project"] == LEAN and g["id"] in set(public)}
    return {g["id"] for g in controls if (f"tests/elab/{g['file']}.lean", g["line"]) in lines}


def uses_of(ids, corpus, rows):
    """The number of uses of `native_decide` that the goals `ids` come from, and of those with every such goal proved in `rows`."""
    use, goals = {g["id"]: (g["project"], g["file"], g["occ"]) for g in corpus["goals"]}, collections.defaultdict(list)
    for i in ids:
        goals[use[i]].append(proved(rows.get(i)))
    return len(goals), sum(map(all, goals.values()))


def timed_goals(ids, runs):
    """Only compare CPU times when all three tactics solved the same goal."""
    return [i for i in ids if all(proved(runs[m].get(i)) and cpu(runs[m][i]) > 0
                                  for m in ("native", "certified", "fast"))]


def by_project(listed, corpus, runs):
    """Compare the same successful goals for speed and all sampled uses for replacement."""
    goals = {g["id"]: g for g in corpus["goals"]}
    sample = [i for k in GROUPS for i in listed[k]]
    groups = collections.defaultdict(list)
    for i in sample:
        groups[goals[i]["project"]].append(i)
    methods = ("native", "certified", "fast")
    yield head("Project", "Uses replaced", "Eligible goals", "Default", "+fast", "Timed goals",
               "Native ms", "Default ms", "+fast ms")
    for name, ids in [("All projects", sample), *sorted(groups.items(), key=lambda pair: (-len(pair[1]), pair[0]))]:
        uses, whole = uses_of(ids, corpus, runs["certified"])
        eligible = [i for i in ids if i not in listed["no_proof"]]
        timed = timed_goals(eligible, runs)
        times = [f"{1000 * statistics.median(cpu(runs[m][i]) for i in timed):,.1f}" if timed else "—"
                 for m in methods]
        if name in groups:
            name = f"[{name.replace('__', '/')}]({goals[ids[0]]['repo']})"
        yield row(name, f"{whole} / {uses}", len(eligible),
                  *(sum(proved(runs[m].get(i)) for i in eligible) for m in methods[1:]), len(timed), *times)


def elapsed(runs, goals):
    """Compare wall times on identical successful goals with all three clocks present."""
    methods = ("native", "certified", "fast")
    triples = [[runs[m].get(i) for m in methods] for i in goals]
    timed = [t for t in triples if all(proved(r) and r.get("us", 0) and r.get("kernel_us") is not None for r in t)]
    if not timed:
        return
    yield "## Elapsed time against `native_decide`\n"
    yield ("We matched goals solved by all three tactics. Elapsed time includes the final kernel check. "
           "The two medians are computed separately. Faster means strictly less elapsed time on that goal.\n")
    yield head("Tactic", "Matched goals", "Median ms", "Median kernel ms", "Faster than `native_decide`")
    for method, records in zip(methods, zip(*timed)):
        def ms(key):
            return f"{statistics.median(r[key] for r in records) / 1000:.2f}"

        wins = sum(r["us"] < t[0]["us"] for r, t in zip(records, timed))
        yield row(f"`{METHODS[method][1]}`", len(records), ms("us"), ms("kernel_us"), wins if method != "native" else "–")


def facts(files, listed, corpus, controls):
    """What README.md says about the benchmark, word for word: the table of the tactics that prove a goal without
    an axiom of their own, the number of goals and why some do not count, the share proved, the goals of Lean's own
    tests, how many of these proofs come from the C code and what gave the others, what the C code proves alone, the
    uses of `native_decide` with every measured goal proved, the comparison with `decide +kernel`, and the cost of the proofs."""
    runs, groups = runs_of(files), groups_of(listed, corpus, controls)
    public, tests = groups["Public goals"], groups["Lean's own tests"]
    measured = sum((listed[k] for k in GROUPS), [])
    projects = {g["project"] for g in corpus["goals"] if g["id"] in set(measured)}
    done = [runs["certified"][i] for i in public if proved(runs["certified"].get(i))]
    both = in_both(public, corpus, controls) & set(tests)  # a goal of both groups counts once in the sums
    once = public + [i for i in tests if i not in both]
    ours, kernel = ({i for i in once if proved(runs[m].get(i))} for m in ("certified", "kernel"))
    known = {g["id"] for g in corpus["goals"] if g["project"] in (LEAN, MATHLIB)}
    route = collections.Counter(runs["certified"][i]["route"] for i in ours)
    out = set(measured) - set(public)
    false = sum(refuted(runs["certified"][i]) for i in out if i in runs["certified"])
    uses, whole = uses_of(measured, corpus, runs["certified"])
    compiled = route["root"] + route["run"]
    median, p90, top = map(bound, spread([cpu(r) for r in done] or [0]))
    return ["\n".join(proved_rows(runs, [m for m in METHODS if m != "native"], groups)),
            f"{len(measured)} goals that `native_decide` proves in the tests of Lean and Mathlib and in "
            f"{len(projects - {LEAN, MATHLIB})} other public projects",
            f"{ {1: 'One', 2: 'Two'}.get(false, false)} of them {'is' if false == 1 else 'are'} false for {'its' if false == 1 else 'their'} "
            f"Lean definitions, and {len(out) - false} compute with partial or opaque operations, for which Lean states no equation",
            f"**{len(done)} of the other {len(public)} ({100 * len(done) / len(public):.0f}%)**",
            f"{len(known.intersection(public))} of the {len(public)} come from the tests of Lean and Mathlib",
            f"{sum(proved(runs['certified'].get(i)) for i in tests)} of the {len(tests)} goals that count in Lean's own tests of `native_decide`",
            f"{f'Only {compiled}' if compiled else 'None'} of these {len(ours)} proofs needed the C code",
            f"{len(both)} goals are in both groups and count once here",
            f"The kernel evaluated {route['decide']} of the decisions directly, {route['symbolic']} took symbolic "
            f"evaluation and {route['rewriting']} took rewriting",
            f"alone it proves {sum(proved(runs['c'].get(i)) for i in public)} of the {len(public)} public goals",
            f"The {len(measured)} goals come from {uses} uses of `native_decide`, and `certified_decide` proves every measured "
            f"goal of {whole} of them",
            f"It proves {f'all but {len(kernel - ours)} of the' if kernel - ours else 'every'} goal"
            f"{'s' if kernel - ours else ''} that `decide +kernel` proves, and {len(ours - kernel)} more",
            f"Half of the {len(done)} proofs of public goals take at most {median} s of CPU time, nine in ten at most {p90} s, "
            f"and all at most {top} s"]


def text(files, others, listed, corpus, controls, sources, sample):
    """`files` and `others`: the results files of METHODS and of OTHERS."""
    runs = runs_of(files)
    methods = [m for m in METHODS if runs[m]]
    public = {g["id"]: g for g in corpus["goals"]}
    never = without_proof(listed, controls)
    groups = groups_of(listed, corpus, controls)
    every = groups["Public goals"] + groups["Lean's own tests"]
    out = []
    w = out.append

    def ran(ids, m):
        return [runs[m][i] for i in ids if i in runs[m]]

    w("# `certified_decide` on goals that `native_decide` proves\n")
    w("Written by `python3 run.py report` from the results files in this directory. Each goal runs in a Lean "
      f"process of its own and is stopped after {CAP} s of CPU time. Public goals keep the options of their "
      "source files, and the goals from Lean's own tests of `native_decide` (the controls) have Lean's defaults. "
      "[How to run it](../README.md).\n")
    w("| Tactic | Results | Measured code | Processor |")
    w("| --- | --- | --- | --- |")
    for m in methods:
        w(row(f"`{METHODS[m][1]}`", f"[{METHODS[m][0]}]({METHODS[m][0]})", measured_code(files[m]),
              ", ".join(sorted({r["cpu"] for r in runs[m].values()}))))
    w("\nFor `certified_decide`, the measured code is a hash of the modules of this repository that the tactic "
      "imports, without their comments. `python3 run.py code` prints it for a checkout. `native_decide` and "
      "`decide +kernel` are tactics of Lean itself.\n")
    for note in dict.fromkeys(f["note"] for f in files.values() if "note" in f):
        w(note + "\n")
    w("## Goals proved\n")
    w("`native_decide` proves every goal of the benchmark. The table leaves out those that are "
      "[false or have no known proof](#goals-that-do-not-count).\n")
    out.extend(proved_rows(runs, methods, groups))
    with_plots = all(m in methods for m in ("native", "certified", "fast")) and timed_goals(groups["Public goals"], runs)
    if with_plots:
        w("\n![Eligible public goals proved and routes taken by the default tactic](goals.svg)")
    known = used_files(listed, corpus, controls)
    fresh = [runs["certified"][i] for i in never_used(listed, corpus, controls) if i not in never and i in runs["certified"]]
    near, far = ([r for r in fresh if (r["id"] in known) == b] for b in (True, False))
    w(f"\nOf the goals never used to develop the tactic, {len(near)} lie in a file that also has a goal we used, and "
      f"`certified_decide` proves {sum(map(proved, near))} of these. It proves {sum(map(proved, far))} of the "
      f"{len(far)} from other files.")
    if all(m in methods for m in ("native", "certified", "fast")):
        w("\n## Replacement by project\n")
        w("A use counts as replaced when the default tactic proves every sampled goal at that source location. "
          "This column includes all sampled uses, even those with an excluded goal. The goal counts omit "
          "[excluded goals](#goals-that-do-not-count). Samples cover selected files in each project.\n")
        w("Times are median CPU milliseconds for the tactic and kernel check on the same goals solved by all "
          "three tactics. Imports and failures are excluded from these medians. See [Cost](#cost) for the "
          "cost of unsuccessful attempts.\n")
        if with_plots:
            w("![Share of uses replaced by project](replacement.svg)\n")
            w("![Cumulative share of matched proofs by CPU time](timing.svg)\n")
        out.extend(by_project(listed, corpus, runs))
        times = list(elapsed(runs, groups["Public goals"]))
        if times:
            w("")
            out.extend(times)
    w("\n## Routes\n")
    w("The direct check, symbolic evaluation and rewriting prove the goal in Lean. The C routes prove it from "
      "[certified C](../../../docs/COVERAGE.md#how-the-decision-proof-works): the root route from the function of the "
      "whole decision, the run route from one run of a function that takes the literals of the goal.\n")
    w(head("Goals and tactic", *ROUTES.values()))
    for m in [m for m in methods if m in OURS]:
        for name, ids in groups.items():
            count = collections.Counter(r["route"] for r in ran(ids, m) if proved(r))
            w(row(f"{name}, `{METHODS[m][1]}`", *(count[k] for k in ROUTES)))
    w("\n## Cost\n")
    w("CPU seconds of the tactic with the kernel check of its proof, and peak memory in MiB of the whole "
      "process, with the imports. The columns have the least value that half of the goals, nine in ten and all of "
      "them do not exceed, rounded up. When the memory of a run was not recorded, the memory columns leave it out and say "
      "how many goals they have.\n")
    w(head("Goals and tactic", "Goals", "CPU, half", "nine in ten", "all", "Memory, half", "nine in ten", "all"))
    for name in ("Public goals", "Lean's own tests"):
        for m in methods:
            for label, keep in (("proved", True), ("not proved", False)):
                rs = [r for r in ran(groups[name], m) if proved(r) == keep]
                if rs:
                    memory = [r["peak_rss_mb"] for r in rs if r["peak_rss_mb"]]
                    cells = [*map(bound, spread(memory))] if memory else ["-"] * 3
                    if len(memory) < len(rs):
                        cells[0] += f" ({len(memory)} goals)"
                    w(row(f"{name}, `{METHODS[m][1]}`, {label}", len(rs), *map(bound, spread([cpu(r) for r in rs])), *cells))
    w("\n## What stops `certified_decide`\n")
    w("Nothing rules out a proof in Lean of these goals, and most are only too large for the limits today. The "
      "results files have the messages of the other tactics too.\n")
    w("| Goal | Outcome | What stopped it |")
    w("| --- | --- | --- |")
    for r in ran(every, "certified"):
        if not proved(r):
            w(row(f"`{r['id']}`", r["outcome"], what_stopped(r["message"])))
    parallel, observed = ([r for i, r in runs_of(others)[m].items() if i not in never] for m in ("async", "observed"))
    if parallel:
        w("\n## With `Elab.async`\n")
        w("Lean's command line checks proofs in tasks of their own. The runs above turn that off (`Elab.async`), so "
          "that the kernel check counts for the goal that needs it. With it on, `certified_decide` proves "
          f"[{sum(map(proved, parallel))} of {len(parallel)} goals](results-async.json) "
          f"({measured_code(others['async'])}).")
        other = [r for r in parallel if r["id"] in runs["certified"] and proved(r) != proved(runs["certified"][r["id"]])]
        if other:
            w("\nThe outcome differs from the run above for:\n")
        for r in other:
            w(f"- `{r['id']}`: {r['outcome']}, above {runs['certified'][r['id']]['outcome']}")
    if observed:
        done = [r for r in observed if proved(r)]
        first = {r["id"] for r in observed} == set(groups["Public goals"][:len(observed)])
        w("\n## `certified_decide +native`\n")
        w("This mode runs the executable of a compiled goal and trusts the run. On "
          f"{f'the first {len(observed)} public goals that count' if first else f'{len(observed)} of the goals that count'}"
          f", it proves [{len(done)}](results-native.json) ({measured_code(others['observed'])})"
          + (f", in {least(min(map(cpu, done)))} to {bound(max(map(cpu, done)))} s of CPU time each" if done else "")
          + ". Such a proof uses the axiom of its run besides `propext`, `Classical.choice` and `Quot.sound`.")
    w("\n## Goals that do not count\n")
    w("`native_decide` proves these too. They are false for their Lean definitions, or they compute with partial or opaque "
      "operations, for which Lean 4.37.0 states no equation, so we know of no proof:\n")
    reasons = collections.defaultdict(list)
    for i, why in never.items():
        reasons[why.rstrip(".")].append(f"`{i}`")
    for why, ids in reasons.items():
        w(f"- {', '.join(ids)}: {one_line(why, 400)}.")
    false = [f"`{i}`" for i in never if i in runs["certified"] and refuted(runs["certified"][i])]
    if false:
        w(f"\n`certified_decide` proves the negation of {len(false)} of these goals: {' and '.join(false)}.")
    where(w, public, listed, corpus, controls, sources, sample)
    w("\n## Every goal\n")
    w("CPU seconds of a proof and its route, or the outcome.\n")
    w("| Goal | " + " | ".join(f"`{METHODS[m][1]}`" for m in methods) + " |")
    w("| --- |" + " --- |" * len(methods))
    for i in every:
        cells = []
        for m in methods:
            r = runs[m].get(i)
            route = f", {ROUTES[r['route']]}" if m in OURS and proved(r) else ""
            cells.append("-" if r is None else number(cpu(r)) + route if proved(r) else r["outcome"])
        w(row(f"`{i}`", *cells))
    return "\n".join(out) + "\n"


def where(w, public, listed, corpus, controls, sources, sample):
    """The section on the choice of the public goals."""
    w("\n## Where the public goals come from\n")
    taken = sum(x["taken"] for x in sample["looked"])
    named = [x for x in sample["named"] if x["taken"]]
    w(f"Lean's `tests/` and Mathlib's `MathlibTest/` are taken whole. The first 1,000 results of GitHub's code "
      f"search for `native_decide` in Lean files lie in {len(sample['order'])} other repositories. In a random "
      f"order (seed {sample['seed']}), {len(sample['looked'])} of them were looked at until {taken} had a file "
      f"with uses whose imports exist on Lean 4.37.0. {len(named)} more were chosen by name. Of a repository, at "
      f"most {sample['files_per_repo']} files were taken at random, or {named[0]['files_per_repo']} of one chosen "
      "by name.\n")
    chosen = len({(g["project"], g["file"], g["occ"]) for g in public.values()})
    broken, false, universe = (sum(part in g["message"] for g in corpus["dropped"])
                               for part in ("uses 'sorry'", "is false", "undefined universe level parameter"))
    fails = len(corpus["dropped"]) - universe
    w(f"`native_decide` proves {len(public)} goals there, from {chosen} uses. It fails on {fails} others, which "
      f"[corpus.json](corpus.json) lists with its message: {broken} need a definition that does not compile on Lean "
      f"4.37.0, {false} are false, and {fails - broken - false} are not closed or do not compile. The list has "
      f"{universe} more, which `native_decide` proves. It has a universe parameter, and this runner takes none.\n")
    both, same = also_controls(corpus, controls), repeats(listed, corpus, controls)
    w(f"Of a use, at most {MAX_PER_USE} goals were taken at random, and of a file at most {MAX_PER_FILE}. A hash of its "
      f"name puts each goal in a fixed order. The first {len(listed['old'])} goals of that order were measured while the "
      f"tactic was developed. The next {len(listed['new'])} and the last {len(listed['rest'])} were listed in "
      "[goals.json](goals.json) before `certified_decide` was run on them. Later we also worked on some of the "
      f"{len(listed['new'])}. {sum(i in both for i in listed['new'] + listed['rest'])} of these "
      f"{len(listed['new'] + listed['rest'])} are also controls, since the same line of a test file of Lean was taken "
      f"twice. So the goals never used to develop the tactic are the last {len(listed['rest'])} without the "
      f"{sum(i in both for i in listed['rest'])} that are controls and {len(same - both)} more with the statement of an "
      "earlier goal.\n")
    files = collections.defaultdict(list)
    for f in corpus["files"]:
        files[f["project"]].append(f)
    goals = collections.Counter(g["project"] for g in public.values())
    w("A file is read when its imports build on Lean 4.37.0.\n")
    w("| Project | Commit | Files | Files read / taken | Goals |")
    w("| --- | --- | --- | ---: | ---: |")
    for p in sources["projects"]:
        read = sum(f["outcome"] == "scanned" for f in files[p["name"]])
        w(row(f"[{p['name']}](https://{p['repo'].removeprefix('https://')})", f"`{p['commit'][:10]}`",
              one_line(p.get("selection", "")), f"{read} / {len(p['files'])}", goals[p["name"]]))
