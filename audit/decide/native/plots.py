"""Static figures for the benchmark, README and site. Regenerate with run.py report."""
import collections
from html import escape
import math
from statistics import median

import report

GREEN, BLUE, INK, GREY = "#147655", "#305ba6", "#172f35", "#49616a"


def text(x, y, label, size=16, color=INK, anchor="start", weight=400):
    return (f'<text x="{x}" y="{y}" font-size="{size}" fill="{color}" text-anchor="{anchor}" '
            f'font-weight="{weight}">{escape(str(label))}</text>')


def figure(title, description, height, elements):
    return "\n".join([
        f'<svg xmlns="http://www.w3.org/2000/svg" width="860" height="{height}" '
        f'viewBox="0 0 860 {height}" role="img" font-family="DejaVu Sans, Arial, sans-serif">',
        f"<title>{escape(title)}</title>", f"<desc>{escape(description)}</desc>",
        '<rect width="100%" height="100%" rx="14" fill="#f5f9f8"/>',
        text(28, 39, title, 23, weight=700), text(28, 68, description, 15, GREY),
        *elements, "</svg>", ""])


def replacements(ids, corpus, runs):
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
        rows.append((f"Other {len(projects) - len(rows)} projects", *report.uses_of(small, corpus, runs["certified"])))
    total, done = report.uses_of(ids, corpus, runs["certified"])
    rows.insert(0, ("All projects", total, done))
    body = []
    for i, (label, n, k) in enumerate(rows):
        y = 111 + i * 34 + (10 if i else 0)
        weight = 700 if not i else 400
        body += [text(28, y, label, 16, weight=weight),
                 f'<rect x="290" y="{y-14}" width="390" height="15" rx="3" fill="#d9e3e3"/>',
                 f'<rect x="290" y="{y-14}" width="{390*k/n:.2f}" height="15" rx="3" fill="{GREEN}"/>',
                 text(768, y, f"{k} / {n}", 15, anchor="end", weight=weight),
                 text(832, y, f"{k/n:.0%}", 15, GREEN, "end", 700)]
    return figure("Where did certified_decide replace native_decide?",
                  "Share of sampled uses with every goal proved. Projects with fewer than ten uses are grouped.",
                  119 + 34 * len(rows), body)


def timings(ids, runs):
    methods = ("native", "certified", "fast")
    timed = report.timed_goals(ids, runs)
    series = [sorted(1000 * report.cpu(runs[m][i]) for i in timed) for m in methods]
    lo = math.floor(math.log10(min(v[0] for v in series)))
    hi = max(lo + 1, math.ceil(math.log10(max(v[-1] for v in series))))
    def x(ms):
        return round(81 + 722 * (math.log10(ms) - lo) / (hi - lo), 2)
    body = []
    for pct in range(0, 101, 25):
        y = 394 - pct * 2.48
        body += [text(68, y+5, f"{pct}%", 14, GREY, "end"),
                 f'<path d="M81 {y}H803" stroke="#cedddc"/>']
    for power in range(lo, hi+1):
        ms = 10**power
        body += [text(x(ms), 419, f"{ms:g} ms" if ms < 1000 else f"{ms/1000:g} s", 14, GREY, "middle"),
                 f'<path d="M{x(ms)} 146V394" stroke="#dfe9e8"/>']
    for j, (values, label, color) in enumerate(zip(series, ("native_decide", "certified_decide", "+fast"),
                                                   (BLUE, GREEN, "#9e4b14"))):
        # Exact empirical distribution, including ties at the CPU clock tick.
        points = ["M81 394"]
        count = 0
        for ms, n in collections.Counter(values).items():
            count += n
            points.append(f"H{x(ms)}V{394-248*count/len(values):.2f}")
        dash = ' stroke-dasharray="5 5"' if j == 2 else ""
        left = (52, 322, 621)[j]
        body += [f'<path d="M{left} 106h30" stroke="{color}" stroke-width="4"{dash}/>',
                 text(left+39, 111, f"{label}  {median(values):.1f} ms", 15, color, weight=700),
                 f'<path d="{"".join(points)}H803" fill="none" stroke="{color}" stroke-width="3"{dash}/>']
    return figure("How many goals finish within a given CPU time?",
                  f"Same {len(timed)} solved goals, including proof checking. Legend shows medians. Each tick is 10× longer.",
                  445, body)


def render(files, listed, corpus):
    runs = report.runs_of(files)
    ids = {i for group in report.GROUPS for i in listed[group]}
    if not report.timed_goals(ids - set(listed["no_proof"]), runs):
        return {}
    return {"replacement.svg": replacements(ids, corpus, runs),
            "timing.svg": timings(ids - set(listed["no_proof"]), runs)}
