"""Figures for the decision benchmark. Regenerate from the saved rows with `python3 run.py report`."""

import collections
from html import escape
import math
from statistics import median

import report

GREEN, BLUE, AMBER = "#08664f", "#275891", "#a24918"
INK, GREY, PAPER, RULE = "#152e38", "#455e6b", "#f6f9fa", "#d8e3e8"
WIDTH = 800


def text(x, y, label, size=16, color=INK, anchor="start", weight=400):
    return (f'<text x="{x}" y="{y}" font-size="{size}" fill="{color}" text-anchor="{anchor}" '
            f'font-weight="{weight}">{escape(str(label))}</text>')


def figure(title, subtitle, description, height, elements):
    return "\n".join([
        f'<svg xmlns="http://www.w3.org/2000/svg" width="{WIDTH}" height="{height}" '
        f'viewBox="0 0 {WIDTH} {height}" role="img" font-family="DejaVu Sans, Arial, sans-serif">',
        f"<title>{escape(title)}</title>", f"<desc>{escape(description)}</desc>",
        f'<rect width="100%" height="100%" rx="14" fill="{PAPER}"/>',
        text(24, 38, title, 22, weight=700), text(24, 65, subtitle, 15, GREY),
        *elements, "</svg>", ""])


def bar(y, label, done, total, color, strong=False):
    """One row. The counts preserve the exact fraction even when the percentage rounds."""
    left, width = 270, 324
    weight = 700 if strong else 400
    return [
        text(24, y, label, 15, weight=weight),
        f'<rect x="{left}" y="{y-13}" width="{width}" height="14" rx="3" fill="{RULE}"/>',
        f'<rect x="{left}" y="{y-13}" width="{width * done / total:.2f}" height="14" rx="3" fill="{color}"/>',
        text(702, y, f"{done} / {total}", 15, anchor="end", weight=weight),
        text(776, y, f"{done / total:.1%}", 15, color, "end", 700)]


def goals(ids, runs):
    """Compare tactics on eligible goals. For partial reports count only goals each tactic tried."""
    body, summary = [], []
    for method, label, color in (("kernel", "decide +kernel", BLUE),
                                 ("certified", "certified_decide", GREEN),
                                 ("fast", "certified_decide +fast", GREEN),
                                 ("c", "Through C only", AMBER)):
        measured = [runs[method][i] for i in ids if i in runs[method]]
        if not measured:
            continue
        done, total = sum(map(report.proved, measured)), len(measured)
        body += bar(105 + 36 * len(summary), label, done, total, color, method == "certified")
        summary.append(f"{label} proved {done} of {total}.")
    routes = collections.Counter(runs["certified"][i]["route"] for i in ids
                                 if report.proved(runs["certified"].get(i)))
    breakdown = (f"Direct check {routes['decide']}   ·   Symbolic evaluation {routes['symbolic']}   ·   "
                 f"Rewriting {routes['rewriting']}   ·   Via C {routes['root'] + routes['run']}")
    y = 96 + 36 * len(summary)
    body += [f'<path d="M24 {y}H776" stroke="{RULE}"/>',
             text(24, y + 29, "How the default tactic proved its goals", 16, weight=700),
             text(24, y + 55, breakdown, 15, GREY)]
    return figure("How many public goals did each tactic prove?",
                  "Eligible goals only. Each proof stays within Lean’s three standard axioms.",
                  " ".join(summary) + " Default proof routes. " + breakdown,
                  y + 78, body)


def replacements(ids, corpus, runs):
    """A use can involve several goals. Include excluded goals here, as in the project table."""
    projects = collections.defaultdict(list)
    for goal in corpus["goals"]:
        if goal["id"] in ids:
            projects[goal["project"]].append(goal["id"])
    rows, small = [], []
    for project, group in projects.items():
        total, done = report.uses_of(group, corpus, runs["certified"])
        if total >= 10:
            rows.append((project.split("__")[-1], total, done))
        else:
            small.extend(group)
    rows.sort(key=lambda r: (-r[1], r[0]))
    if small:
        rows.append((f"Other {len(projects) - len(rows)} projects",
                     *report.uses_of(small, corpus, runs["certified"])))
    total, done = report.uses_of(ids, corpus, runs["certified"])
    rows.insert(0, ("All projects", total, done))
    body = [f'<path d="M24 124H776" stroke="{RULE}"/>']
    for i, (label, n, k) in enumerate(rows):
        body += bar(105 + i * 33 + (11 if i else 0), label, k, n, GREEN if not i else BLUE, not i)
    y = 112 + 33 * len(rows)
    note = "Projects with fewer than ten sampled uses are grouped. Counts include excluded goals."
    body += [text(24, y, note, 15, GREY)]
    return figure("Where did certified_decide replace native_decide?",
                  "A use counts only if the default tactic proved every sampled goal at that location.",
                  " ".join(f"{label} {k} of {n}." for label, n, k in rows) + " " + note,
                  y + 24, body)


def timings(ids, runs):
    """Exact cumulative distributions, with ties at the CPU clock tick and equal goal sets."""
    timed = report.timed_goals(ids, runs)
    methods = ("native", "certified", "fast")
    series = [sorted(1000 * report.cpu(runs[m][i]) for i in timed) for m in methods]
    lo = math.floor(math.log10(min(v[0] for v in series)))
    hi = max(lo + 1, math.ceil(math.log10(max(v[-1] for v in series))))

    def x(ms):
        return round(78 + 674 * (math.log10(ms) - lo) / (hi - lo), 2)

    body, summary = [], []
    for pct in range(0, 101, 25):
        y = 397 - pct * 2.54
        body += [text(64, y + 5, f"{pct}%", 14, GREY, "end"),
                 f'<path d="M78 {y}H752" stroke="{RULE}"/>']
    for power in range(lo, hi + 1):
        ms = 10**power
        label = f"{ms:g} ms" if ms < 1000 else f"{ms/1000:g} s"
        body += [text(x(ms), 421, label, 14, GREY, "middle"),
                 f'<path d="M{x(ms)} 143V397" stroke="{RULE}"/>']
    for values, label, color, left, dash in zip(series, ("native_decide", "certified_decide", "+fast"),
                                                (BLUE, GREEN, AMBER), (30, 292, 594),
                                                ("2 4", "", "9 6")):
        points = ["M78 397"]
        count = 0
        for ms, n in collections.Counter(values).items():
            count += n
            points.append(f"H{x(ms)}V{397-254*count/len(values):.2f}")
        style = f' stroke-dasharray="{dash}"' if dash else ""
        mid = median(values)
        summary.append(f"{label} median {mid:.1f} ms.")
        body += [f'<path d="M{left} 103h31" stroke="{color}" stroke-width="4"{style}/>',
                 text(left + 40, 108, f"{label}  {mid:.1f} ms", 15, color, weight=700),
                 f'<path d="{"".join(points)}H752" fill="none" stroke="{color}" stroke-width="3"{style}/>']
    note = "CPU time includes kernel checking. Each tick takes ten times as long."
    body.append(text(400, 453, note, 15, GREY, "middle"))
    return figure("What share of goals finished within each time?",
                  f"The same {len(timed)} solved goals. The key shows medians. Imports and failures are excluded.",
                  f"Share of {len(timed)} matched goals by CPU time. " + " ".join(summary) + " " + note,
                  475, body)


def render(files, listed, corpus):
    runs = report.runs_of(files)
    ids = {i for group in report.GROUPS for i in listed[group]}
    eligible = ids - set(listed["no_proof"])
    if not report.timed_goals(eligible, runs):
        return {}
    return {"goals.svg": goals(eligible, runs),
            "replacement.svg": replacements(ids, corpus, runs),
            "timing.svg": timings(eligible, runs)}



def paired(stream):
    """Compare elapsed times on the same public goals, grouped by the default proof route."""
    import csv

    rows = [r for r in csv.DictReader(stream) if r["sample"] in ("public", "held-out")]
    methods = [("native", "native_decide", BLUE), ("certified", "certified_decide", GREEN),
               ("fast", "certified_decide +fast", AMBER)]
    if not rows or len({r["id"] for r in rows}) != len(rows):
        raise ValueError("expected one timing row per public goal")
    if not all(r[f"{m}_proved"] == "1" and int(r[f"{m}_us"]) > 0 for r in rows for m, _, _ in methods):
        raise ValueError("a matched timing needs all three proofs")
    routes = collections.defaultdict(list)
    for row in rows:
        routes[row["certified_route"]].append(row)
    labels = {"decide": "Direct check", "symbolic": "Symbolic evaluation", "rewriting": "Rewriting"}
    groups = [("All public goals", rows)] + [(labels.get(k, k), rs) for k, rs in
                                             sorted(routes.items(), key=lambda pair: -len(pair[1]))]
    # Each CSV row already holds the median of the trials for a single goal.
    data = [[median(int(r[f"{m}_us"]) for r in rs) / 1000 for m, _, _ in methods] for _, rs in groups]
    largest = max(max(times) for times in data)
    body, desc = [], []
    for left, (_, method, color) in zip((24, 234, 479), methods):
        body.extend([f'<rect x="{left}" y="89" width="14" height="14" fill="{color}" rx="2"/>',
                     text(left + 22, 102, method, 15, color, weight=700)])
    for i, ((label, rs), times) in enumerate(zip(groups, data)):
        y = 130 + 92 * i
        body.extend([text(24, y + 27, label, 16, weight=700),
                     text(24, y + 50, f"{len(rs)} goals" if len(rs) > 1 else "1 goal", 14, GREY),
                     f'<path d="M24 {y-12}H776" stroke="{RULE}"/>'])
        desc.append(f"{label}, {len(rs)} goals.")
        for j, ((_, method, color), ms) in enumerate(zip(methods, times)):
            top = y + 23 * j
            width = 460 * ms / largest
            body.extend([f'<rect x="213" y="{top}" width="{width:.2f}" height="14" fill="{color}" rx="2"/>',
                         text(round(222 + width, 2), top + 12, f"{ms:.2f} ms", 14, INK)])
            desc.append(f"{method} {ms:.2f} ms.")
    return figure("How long did each proof take compared with native_decide?",
                  "Median elapsed time for the tactic and kernel check. Groups use the default proof route.",
                  " ".join(desc), 130 + 92 * len(groups), body)
