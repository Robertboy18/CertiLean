"""Regenerate or check the Init and Std figure and the census summaries in the guides."""

import argparse
from html import escape
from pathlib import Path
import subprocess

from model import Census, lean_version, percent, read_rows

ROOT = Path(__file__).resolve().parents[2]
START, END = "<!-- census -->", "<!-- /census -->"
INK, MUTED, GREEN, LIGHT, RULE = "#152e38", "#455e6b", "#08664f", "#75b6a5", "#dce5eb"


def area_counts(count, areas):
    """Green claims, the subset starting at the source, and all names. Keep small areas in view."""
    def row(prefix):
        return tuple(count(prefix + k) for k in ("green", "green_source", "names"))

    yield "All areas", row("")
    ranked = sorted(((a, row(f"a:{a}:")) for a in areas), key=lambda p: (-p[1][2], p[0]))
    yield from ranked[:6]
    if len(ranked) > 6:
        yield "Other areas", tuple(map(sum, zip(*(values for _, values in ranked[6:]))))


def figure(count, areas, commit):
    """A row spans all eligible names in its area. The green count includes the source proofs."""
    def text(x, y, label, size=16, color=INK, end=False, weight=400):
        return (f'<text x="{x}" y="{y}" font-size="{size}" fill="{color}" '
                f'text-anchor="{"end" if end else "start"}" font-weight="{weight}">'
                f'{escape(str(label))}</text>')

    rows = list(area_counts(count, areas))
    title = "Compiler verification in Init and Std"
    desc = [f"Census at {commit[:10]}. Each row shows all green claims and the subset "
            "with a Level 2 proof from Lean source to C."]
    body = [text(24, 38, title, 22, weight=700), text(776, 38, commit[:10], 15, MUTED, end=True)]
    legend = [(24, "Level 2 · Lean source → C", GREEN), (271, "Level 1 only", LIGHT)]
    if count("green") < count("names"):
        legend.append((496, "Still open", RULE))
    for x, label, color in legend:
        body += [f'<rect x="{x}" y="58" width="15" height="15" rx="2" fill="{color}"/>',
                 text(x + 23, 71, label, 15)]
    body += [text(24, 109, "Area", 14, MUTED), text(510, 109, "Eligible", 14, MUTED, True),
             text(664, 109, "Optimized Lean → C", 14, MUTED, True), text(776, 109, "Source → C", 14, MUTED, True)]
    for i, (name, (green, source, n)) in enumerate(rows):
        y = 141 + i * 35 + (9 if i else 0)
        weight = 400 if i else 700
        desc.append(f"{name}: {green:,} of {n:,} green, including {source:,} at Level 2.")
        body.append(text(24, y, name, 15, weight=weight))
        for value, color in ((n, RULE), (green, LIGHT), (source, GREEN)):
            if value:
                body.append(f'<rect x="149" y="{y-14}" width="{285 * value / n:.2f}" '
                            f'height="16" fill="{color}"/>')
        body += [text(510, y, f"{n:,}", 15, INK, True, weight),
                 text(664, y, f"{green:,}", 15, INK, True, weight),
                 text(776, y, f"{source:,}", 16, GREEN, True, 700)]
    bottom = 157 + 35 * len(rows)
    body += [f'<path d="M24 156H776" stroke="{RULE}"/>',
             text(24, bottom, "Green counts all functions at Level 1 or higher. Dark green shows the Level 2 subset.", 15, MUTED)]
    height = bottom + 24
    return "\n".join([
        f'<svg xmlns="http://www.w3.org/2000/svg" width="800" height="{height}" '
        f'viewBox="0 0 800 {height}" role="img" font-family="DejaVu Sans, Arial, sans-serif">',
        f"<title>{title}</title>", f"<desc>{escape(' '.join(desc))}</desc>",
        '<rect width="100%" height="100%" rx="14" fill="#f6f9fa"/>', *body, "</svg>", ""])


def summary(facts, commit, lean, detail):
    f = facts
    link = f"[{commit[:10]}](https://github.com/Robertboy18/CertiLean/commit/{commit})"
    covered = (f"all {f['names']:,}" if f["green"] == f["names"] > 0
               else f"{f['green']:,} of {f['names']:,}")
    source_share = percent(f["green_source"], f["names"])
    out = [f"**Compiler verification in Init and Std · Lean {lean} · {link}**", "",
           f"- **Level 1 · Optimized Lean → C.** We verified the generated C for **{covered} eligible functions**",
           "  in our Init and Std census. Under each theorem’s conditions, every terminating run of",
           "  the optimized Lean code has a matching run in the C model.",
           f"- **Level 2 · Lean source → C.** For **{f['green_source']:,} of those functions** ({source_share} of all eligible functions),",
           "  we proved the C terminates and returns the Lean result on every input the theorem covers.",
           "- **Level 3 · Lean source → assembly.** We verify selected calls down to the x86-64 model.",
           "  These have separate compilation proofs.", "",
           f"The census excludes {f['never']:,} names with no declaration or no code of their own."]
    if f["unreported"]:
        out += [f"The denominator includes {f['unreported']:,} names still waiting for a module report."]
    if detail:
        out += ["", "| Result | Functions | What it means |", "| --- | ---: | --- |",
                f"| Green | {f['green']:,} | Lean checked the claim under its stated conditions |",
                f"| Initializers | {f['initializers']:,} | Initialization must terminate |",
                f"| Assumed | {f['assumed']:,} | One or more registered assumptions |",
                f"| Conditional | {f['conditional']:,} | Further premises or an unclassified claim |",
                f"| Red | {f['red']:,} | No certificate |",
                f"| Missing | {f['missing']:,} | Name absent from a completed report |",
                f"| Unreported | {f['unreported']:,} | No report for the module |"]
    given = f["given"]
    callbacks = (f"{given:,} require callbacks supplied by the caller to run correctly."
                 if isinstance(given, int) else "the number with callback conditions is unknown.")
    out += ["", f"Among the green results, {f['memory']:,} have extra memory conditions and",
            callbacks, "A function can have both conditions."]
    return "\n".join(out)


def replace_section(text, new):
    if text.count(START) != 1 or text.count(END) != 1 or text.index(END) < text.index(START):
        raise ValueError("expected exactly one marked census section")
    return text.split(START)[0] + START + "\n\n" + new + "\n\n" + END + text.split(END)[1]


def outputs(root, census, commit, lean):
    """Prepare both documents before changing either one."""
    updated = {}
    for path in ("README.md", "docs/COVERAGE.md"):
        old = (root / path).read_text(encoding="utf-8")
        new = summary(census.facts, commit, lean, path == "docs/COVERAGE.md")
        updated[path] = replace_section(old, new)
    updated["docs/figures/coverage.svg"] = figure(census.facts.__getitem__, census.area_modules, commit)
    return updated


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tsv", required=True)
    parser.add_argument("--census-commit", required=True)
    parser.add_argument("--write", action="store_true", help="update files instead of checking them")
    args = parser.parse_args()
    commit = subprocess.check_output(["git", "-C", str(ROOT), "rev-parse", "--verify", "--end-of-options",
                                      args.census_commit + "^{commit}"], text=True).strip()
    census = Census(read_rows(args.tsv))
    changes = outputs(ROOT, census, commit, lean_version(ROOT, commit))
    for path, new in changes.items():
        target = ROOT / path
        if target.exists() and target.read_text(encoding="utf-8") == new:
            continue
        if not args.write:
            raise SystemExit(f"{path} differs from the census. Run again with --write to update it.")
        target.write_text(new, encoding="utf-8")
        print(f"Updated {path}")


if __name__ == "__main__":
    main()
