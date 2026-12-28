"""Builds the public site from a census.

    python3 scripts/site/build.py --tsv census.tsv --census-commit "$CENSUS_COMMIT" --out site/

`--tsv` is the census, a row per name with the columns of `model.FIELDS` (README.md says what they hold); the
site publishes it as census.tsv. Every count on the pages comes from it and from the documents that
`sources.json` names. The pages link into the repository at `--commit`, the checkout's HEAD by default. The
fonts, under the SIL Open Font License, are not in the repository: they come from `assets/fonts/` of the
published site, the branch `--fonts` (`origin/gh-pages` or `public/gh-pages` by default). `check.py` checks the
result.
"""

import argparse
from collections import defaultdict
import json
from pathlib import Path
import re
import hashlib
import shutil
import subprocess
import sys

import api
import reference
import figures
import graph
import snapshot
from layout import HERE, REPO, Site, esc
from markdown import Renderer
from model import (CATEGORIES, COLUMNS, COLUMN_TITLES, DEC19_LABELS, LONG, NEVER, NO_LEVEL3, SHORT, WHY, Census,
                   area, document, lean_version, premise_name, read_rows, source_facts)

MONTHS = ("January", "February", "March", "April", "May", "June", "July", "August", "September", "October",
          "November", "December")
# The order of the names of a module on its group page: what is left first.
ORDER = ("red", "conditional", "initializers", "assumed", "green", "missing", "unreported")
# What the claim for closures of certified functions still asks, by the column `callbacks`.
SECOND_CLAIM = {"certified": " whose callback dependencies all have certificates",
                "program": " that also asks other code to leave the constants it reads unchanged",
                "domain": " that also has a condition on the closures in the constants it reads",
                "needs": " that needs a function that is not one of them yet"}
FIGURES = {"docs/figures/rocq-vs-lean.png": "figures/rocq-vs-lean.json",
           "docs/figures/leanexe-vs-certilean.png": "figures/leanexe-vs-certilean.json"}


def git(repo, *args):
    return subprocess.run(["git", "-C", str(repo), *args], check=True, capture_output=True, text=True).stdout.strip()


def day(date):
    """2026-12-20 as December 20, 2026."""
    y, m, d = (int(p) for p in date.split("-"))
    return f"{MONTHS[m - 1]} {d}, {y}"


def cap(text):
    return text[:1].upper() + text[1:]


def quote(text):
    return f'"{esc(text)}"'


def bare(name):
    """A name without `_private.<module>.<n>.`, `Std.` and leading `_` or `«`, as the index of names sorts it."""
    name = re.sub(r"^_private\.(?:[^.]+\.)*?\d+\.", "", name)
    return re.sub(r"^Std\.", "", name).lstrip("_«")


def letter(name):
    """The letter a name is listed under: the first letter of `bare(name)`."""
    first = bare(name)[:1].upper()
    return first if "A" <= first <= "Z" else "other"


class Build:
    def __init__(self, repo, tsv, census_commit, commit=None, fonts=None, *, api_dir=None, interactive=False):
        self.repo, self.fonts = Path(repo).resolve(), fonts
        self.commit = git(self.repo, "rev-parse", "--verify", "--end-of-options", (commit or "HEAD") + "^{commit}")
        self.census_commit = git(self.repo, "rev-parse", f"{census_commit}^{{commit}}")
        self.census_date = git(self.repo, "show", "-s", "--format=%cs", self.census_commit)
        self.lean = lean_version(self.repo, self.commit)
        self.tsv = Path(tsv)
        self.census = Census(read_rows(self.tsv))
        facts = dict(self.census.facts)
        facts.update(source_facts(self.repo, json.loads((HERE / "sources.json").read_text()), self.commit))
        self.reference = None
        if api_dir:
            self.reference = reference.Reference(api.read_export(api_dir, self.repo, self.commit))
        self.site = Site(self.commit, self.lean, facts, interactive=interactive, api=bool(api_dir))
        self.classes = json.loads((HERE / "classes.json").read_text())
        self.names = {r.name: r for r in self.census.all}
        self.known = {}
        self.pages = {}

    # Links and placeholders.

    def exists(self, path):
        if path not in self.known:
            done = subprocess.run(["git", "-C", str(self.repo), "cat-file", "-e", f"{self.commit}:{path}"],
                                  capture_output=True)
            self.known[path] = done.returncode == 0
        return self.known[path]

    def blob(self, path):
        if not self.exists(path):
            raise ValueError(f"{path} is not in the repository at {self.commit}")
        return self.site.blob(path)

    def tree(self, path):
        if not self.exists(path):
            raise ValueError(f"{path} is not in the repository at {self.commit}")
        return self.site.tree(path)

    def group_page(self, group):
        return f"progress-{group}.html"

    def name_link(self, name):
        r = self.names[name]
        if r.now in NEVER:
            return f"never.html#{esc(name)}"
        return f"{self.group_page(self.census.group_of[r.module])}#{esc(name)}"

    def example(self, name):
        """Show the exact copyable block from the README at the documentation revision."""
        readme = document(self.repo, self.commit, "README.md")
        blocks = re.findall(rf"^<!-- example {re.escape(name)} -->\n```\w+\n(.*?)\n```$", readme, re.M | re.S)
        if len(blocks) != 1:
            raise ValueError(f"expected one README example named {name}")
        code = esc(blocks[0])
        if name.endswith(".lean"):
            code = re.sub(r"^(import|open|theorem|def|example|certilean|certilean_everywhere|#eval|#check|#print axioms)\b",
                          r'<span class="kw">\1</span>', code, flags=re.M)
            code = re.sub(r"^([ \t]*--[^\n]*)$", r'<span class="cm">\1</span>', code, flags=re.M)
            code = re.sub(r"\b(0x[A-F0-9]+|[0-9]+)\b", r'<span class="nu">\1</span>', code)
        return f'<div class="code"><pre><code>{code}</code></pre></div>'

    def fill(self, text, blocks):
        def one(m):
            kind, arg = m[1], m[2]
            if kind == "num":
                return self.site.num(arg)
            if kind == "pct":
                return self.site.pct(*arg.split("/"))
            if kind == "blob":
                return self.blob(arg)
            if kind == "tree":
                return self.tree(arg)
            if kind == "name":
                return self.name_link(arg)
            if kind == "example":
                return self.example(arg)
            if kind == "block":
                return blocks[arg]
            raise ValueError(f"unknown placeholder {m[0]}")
        return re.sub(r"\{\{(\w+):([^}]*)\}\}", one, text)

    def render(self, path, images=None, anchors=None, skip_title=True, text=None):
        renderer = Renderer(self.site, path, images=images, exists=self.exists, anchors=anchors)
        title, html = renderer.render(text if text is not None else document(self.repo, self.commit, path), skip_title)
        if renderer.missing:
            raise ValueError(f"{path} links to {', '.join(sorted(set(renderer.missing)))}, which do not exist")
        return title, html

    def add(self, name, title, body, wide=False):
        self.pages[name] = self.site.page(name, title, body, wide)

    # Pieces.

    def green_conditions(self):
        """A callback condition and a memory condition can apply to the same function."""
        n, facts = self.site.num, self.census.facts
        rest = "" if facts["given:certified"] == "unknown" else (
            f" For {n('given:certified')} of them every function the claim needs has a "
            f"certificate too. Another {n('given:program')} also need code without a certificate to leave the constants that they read "
            "unchanged.")
        worlds = "" if facts["given:worlds"] == "unknown" else (
            f"<p>Of the functions with the callback condition, {n('given:worlds')} have a second claim without it. That claim is about "
            "callers whose callbacks come from certified functions in one program. The program must contain their C code and meet their runtime and memory conditions."
            f"{rest}</p>")
        return (f"<p>Of the green functions, {n('given')} require callbacks supplied by the caller to run correctly "
                f"and {n('memory')} have extra memory conditions. A function can appear in both groups.</p>" + worlds)

    def counts_row(self, prefix, head, extra=""):
        cells = "".join(f'<td class="num">{self.site.num(prefix + c)}</td>' for c, _ in COLUMNS)
        share = self.site.pct(prefix + "green", prefix + "names")
        return (f"<tr><td>{head}</td><td>{self.site.bar(prefix)}</td><td class=\"num\">{share}</td>"
                f'<td class="num">{self.site.num(prefix + "names")}</td>{cells}{extra}</tr>')

    def counts_head(self, first, extra=""):
        return (f"<thead><tr><th>{first}</th><th></th><th>Coverage</th><th>Names</th>"
                + "".join(f"<th>{esc(COLUMN_TITLES[c])}</th>" for c, _ in COLUMNS) + f"{extra}</tr></thead>")

    def categories_table(self):
        rows = []
        for c in (c for c in CATEGORIES if c not in NEVER):
            rows.append(f'<tr><td><span class="key {self.column_of(c)}"></span>{esc(self.label(c))}</td>'
                        f'<td class="num">{self.site.num(c)}</td><td>{esc(self.long(c))}</td></tr>')
        return ('<table class="t"><thead><tr><th>Category</th><th>Names</th><th>What it means</th></tr></thead>'
                f"<tbody>{''.join(rows)}</tbody></table>")

    def column_of(self, category):
        return next(c for c, ks in COLUMNS if category in ks)

    def label(self, category):
        return SHORT[category].format(lean=self.lean)

    def long(self, category):
        return LONG[category].format(lean=self.lean)

    # Pages.

    @staticmethod
    def plot(name, svg):
        return (f'<figure class="fig plot" id="plot-{name}"><div class="scroll" '
                f'tabindex="0">{svg}</div></figure>')

    def index(self):
        blocks = {}
        for name in ("goals", "replacement", "timing", "paired"):
            svg = document(self.repo, self.commit, f"audit/decide/native/{name}.svg")
            blocks[name] = self.plot(name, svg)
        body = self.fill((HERE / "pages/index.html").read_text(), blocks)
        self.add("index.html", "CertiLean", body, wide=True)

    def census_link(self):
        return f'<a href="{REPO}/commit/{self.census_commit}"><code>{self.census_commit[:7]}</code></a>'

    def template(self, name, title, wide=False, extra=None):
        blocks = {"date": esc(day(self.census_date)), "census": self.census_link(),
                  "lean": esc(self.lean), **(extra or {})}
        self.add(name, title, self.fill((HERE / "pages" / name).read_text(), blocks), wide)

    def roadmap(self):
        title, html = self.render("docs/ROADMAP.md")
        body = (f'<h1 class="page-title">{esc(title or "Roadmap")}</h1>\n'
                f'<p class="page-sub">What would it take to verify Lean’s compiler for every program in a supported language?</p>\n<div class="roadmap">{html}</div>')
        self.add("roadmap.html", "Roadmap", body)

    def compare(self):
        images, problems = {}, []
        for png, spec in FIGURES.items():
            svg, found = figures.render(figures.load(HERE / spec))
            images[png] = f'<div class="scroll">{svg}</div>'
            problems += found
        if problems:
            raise ValueError("figures: " + "; ".join(problems))
        title, html = self.render("docs/COMPARISON.md", images=images)
        body = (f'<h1 class="page-title">{esc(title or "Comparison")}</h1>\n'
                f'<p class="page-sub">Which compiler passes does each proof cover? Follow the arrows from source to target in each diagram.</p>\n{html}')
        self.add("compare.html", "Comparison", body)

    def progress(self, out):
        n = self.site.num
        complete = self.census.facts["green"] == self.census.facts["names"] > 0
        group = "the functions we checked" if complete else f"the {n('names')} functions in our census"
        chart = snapshot.figure(self.census.facts.__getitem__, self.census.area_modules, self.census_commit)
        parts = ['<h1 class="page-title">Coverage of Lean’s core and standard libraries</h1>',
                 f'<p class="page-sub">Lean {esc(self.lean)} · {self.census_link()} · {esc(day(self.census_date))}</p>',
                 '<p>We check a fixed list of functions in <code>Init</code> (core) and <code>Std</code> (standard library). '
                 'The compiler and elaborator in <code>Lean</code>, the Lake build tool and third-party libraries are outside this count.</p>',
                 '<dl class="levels">',
                 '<dt>Level 1 · Optimized Lean → C</dt>',
                 f"<dd><strong>{self.site.pct('green', 'names')} of {group}</strong>. The C can match each terminating run "
                 "of optimized Lean under the theorem’s conditions.</dd>",
                 '<dt>Level 2 · Lean source → C</dt>',
                 f'<dd><a href="source.html">{n("green_source")} functions</a> also have a proof that the C terminates '
                 'and returns the result of the original Lean definition on every input covered by the proof.</dd>',
                 '<dt id="assembly-coverage">Level 3 · Lean source → assembly</dt>',
                 f'<dd><a href="assembly.html">Selected calls</a>. The assembly package has {n("src:worked_examples")} '
                 f'worked examples. Its source lists {n("src:witness_targets")} distinct targets from the two libraries. '
                 'Those targets count entries in the source tree. They do not measure how many functions have an '
                 'assembly proof for every input.</dd></dl>',
                 '<h2>Coverage by library area</h2>',
                 '<p>We count each function once. Dark green shows the Level 2 subset of Level 1. '
                 'Assembly proofs are separate.</p>', self.plot("coverage", chart),
                 '<div class="overall">', self.site.bar("", big=True), self.site.legend(), "</div>",
                 '<p><a href="names-A.html">Find a function</a> · <a href="source.html">See Level 2 functions</a> · '
                 '<a href="#areas">Browse by area</a> · '
                 '<a href="#graph">See dependencies</a> · <a href="census.tsv">Download the census</a></p>',
                 '<h2 id="categories">Reading the results</h2>', self.categories_table(), self.green_conditions(),
                 f"<p>The census spans {n('modules')} modules. The reports omit {n('unmeasured')} eligible names. "
                 f"Another <a href=\"never.html\">{n('never')} names have no declaration or no code of their own</a>.</p>"]
        parts += self.assumptions_section()
        parts += self.source_section()
        parts += self.changes_section()
        parts += self.areas_section()
        parts += self.graph_section(out)
        if self.census.facts["red"]:
            parts += self.classes_section()
        if self.census.facts["conditional"]:
            parts += self.premises_section()
        self.add("progress.html", "Coverage", "\n".join(parts), wide=True)

    def assumptions_section(self):
        c, n = self.census, self.site.num
        out = ['<h2 id="assumptions">Which assumptions remain?</h2>']
        if not c.assumptions:
            out.append("<p>No result rests on a registered assumption.</p>")
            return out
        out.append(f"<p>{n('assumed')} names are certified under registered assumptions and counted separately "
                   "from green names. A name can rest on several assumptions.</p>")
        rows = "".join(f"<tr><td><code>{esc(a)}</code></td><td class=\"num\">{n(f'assumption:{a}')}</td>"
                       f"<td class=\"num\">{n(f'assumption:{a}:other')}</td></tr>" for a in c.assumptions)
        out.append('<div class="scroll"><table class="t"><thead><tr><th>Assumption</th><th>Green under it</th>'
                   f"<th>Other names that state it</th></tr></thead><tbody>{rows}</tbody></table></div>")
        return out

    def source_section(self):
        n = self.site.num
        kinds = ", ".join(f"{n(f'nolevel3:{k}')} {k}" for k in NO_LEVEL3)
        return ['<h2 id="source-c"><span id="level3"></span>Level 2 · Lean source → C</h2>',
                f"<p>For {n('level3')} functions in the green and assumed categories, the checker also proves "
                f'that the C computes the Lean definition (<a href="how.html#proof-scope">total correctness</a>). '
                f'In those categories, <a href="never.html#level3">{n("nolevel3")} functions</a> lack a usable '
                f"source equation. These include {kinds} definitions.</p>",
                '<p><a href="source.html">See every green function with a Lean source → C proof</a>.</p>']

    def source_proofs(self):
        """Index the green subset with total correctness, keeping the conditions one click away."""
        by_area = defaultdict(list)
        for row in self.census.rows:
            if row.now == "green" and row.level3:
                by_area[area(row.module)].append(row)
        areas = sorted(by_area)
        parts = ['<p class="crumb"><a href="progress.html">Coverage</a></p>',
                 '<h1 class="page-title">Level 2 · Lean source → C</h1>',
                 '<p class="page-sub">Core and standard libraries · '
                 f'{self.census_link()}</p>',
                 '<p>For each name here, the modeled C call terminates and returns the Lean result for '
                 'every represented input under the stated conditions. Choose a function to see its verdict. '
                 'Check the <a href="how.html#verdicts">runtime and caller conditions</a> before using the proof. A <a href="assembly.html#bridge">Level 3 proof</a> also checks a specific compilation to assembly.</p>',
                 '<nav class="letters" aria-label="Areas">' +
                 "".join(f'<a href="#area-{esc(a)}">{esc(a)}</a>' for a in areas) + "</nav>"]
        for a in areas:
            names = sorted(r.name for r in by_area[a])
            links = "".join(f'<li class="green"><a href="{self.name_link(n)}"><code>{esc(n)}</code></a></li>'
                            for n in names)
            parts.append(f'<h2 id="area-{esc(a)}">{esc(a)} '
                         f'<span class="cnt">{self.site.num(f"a:{a}:green_source")}</span></h2>'
                         f'<ul class="fns">{links}</ul>')
        self.add("source.html", "Lean source → C proofs", "\n".join(parts), wide=True)

    def changes_section(self):
        c, n = self.census, self.site.num
        assumed = (f" and {n('gained:assumed')} green under stated assumptions"
                   if self.site.facts["gained:assumed"] else "")
        out = ['<h2 id="changes">Since December 19</h2>',
               f"<p>The census of December 19 had {n('dec19:green')} green names. Since then {n('gained')} names "
               f"became green{assumed}. In all, {n('changed')} names changed category "
               f'(<a href="changes.html">by name</a>).</p>']
        if c.regressions:
            items = "".join(f'<li class="{r.now}"><a href="{self.name_link(r.name)}"><code>{esc(r.name)}</code></a> '
                            f'<span class="why">now {esc(self.label(r.now))}</span></li>' for r in c.regressions)
            out.append(f"<p>{n('regressions')} names that were green on December 19 are not green now:</p>"
                       f'<ul class="fns">{items}</ul>')
        else:
            out.append(f"<p>Every function that was green on December 19 stayed green ({n('regressions')} regressions).</p>")
        rows = "".join(f"<tr><td>{esc(DEC19_LABELS[old].format(lean=self.lean))}</td>"
                       f"<td>{esc(DEC19_LABELS.get(now, now).format(lean=self.lean))}</td>"
                       f'<td class="num">{n(f"t:{old}:{now}")}</td></tr>'
                       for (old, now), _ in sorted(c.transitions.items(), key=lambda kv: (-kv[1], kv[0])))
        out.append('<table class="t"><thead><tr><th>December 19</th><th>Now</th><th>Names</th></tr></thead>'
                   f"<tbody>{rows}</tbody></table>")
        return out

    def areas_section(self):
        c = self.census
        rows = []
        for a in sorted(c.area_modules):
            groups = ", ".join(f'<a href="{self.group_page(g)}">{esc(g)}</a>' for g in c.areas.get(a, []))
            rows.append(self.counts_row(f"a:{a}:", f"<code>{esc(a)}</code>", f"<td>{groups}</td>"))
        head = self.counts_head("Area", "<th>Groups</th>")
        return ['<h2 id="areas">By area</h2>',
                "<p>Select a group to see its modules and the verdict for each function.</p>",
                f'<div class="scroll"><table class="t areas">{head}<tbody>{"".join(rows)}</tbody></table></div>']

    def graph_section(self, out):
        drawing, tsv, arrows, rest = graph.svg(self.census)
        (out / "graph.tsv").write_text(tsv, encoding="utf-8")
        intro = (f"Explore all {self.site.num('groups')} module groups. Each arrow points from a caller "
                 "to another group it calls. Counts include each destination module listed in the census "
                 "once per function, regardless of how often the function calls it.")
        if not arrows:
            intro = "The census lists no calls between these groups."
        elif rest:
            intro += " Groups without a listed connection have dashed borders."
        links = '<a href="#call-list">Text view</a> · <a href="graph.tsv" download>Download call counts</a>'
        individual = self.census if self.site.interactive else None
        tip = (" Choose Module to see a module’s callers and callees, including calls within its group."
               if individual and drawing else "")
        listing = graph.index(self.census, arrows)
        full = ['<section class="full-map"><h1 class="page-title" id="graph">Calls between module groups</h1>',
                f'<p class="page-sub"><a href="progress.html#graph">Coverage</a> · {self.census_link()} · {links}</p>',
                f"<p>{intro}{tip}</p>", graph.panel(drawing, detail=individual), self.site.legend(), listing,
                "</section>"]
        self.add("graph.html", "Calls between module groups", "\n".join(full), wide=True)
        return ['<h2 id="graph">Which groups call each other?</h2>',
                f'<p>{intro}</p><p><a href="graph.html">Open the full graph</a> · {links}</p>',
                graph.panel(drawing), self.site.legend(), listing]

    def classes_section(self):
        c, n = self.census, self.site.num
        missing = [b for b in c.classes if b not in self.classes["classes"]]
        if missing:
            raise ValueError(f"classes.json: no description of {', '.join(missing)}")
        rows = "".join(f"<tr><td><code>{esc(b)}</code></td><td class=\"num\">{n(f'class:{b}:only')}</td>"
                       f"<td class=\"num\">{n(f'class:{b}:listed')}</td><td>{self.classes['classes'][b]}</td></tr>"
                       for b in c.classes)
        return ['<h2 id="red">What blocks a certificate?</h2>',
                f"<p>{n('red:oneclass')} red functions list a single "
                f'<a href="{self.blob(self.classes["source"])}">class of blocker</a>. '
                f"One function can appear in several rows of the Listed column. For {n('red:noclass')} functions, "
                "the group page gives a reason outside these classes.</p>",
                '<div class="scroll"><table class="t"><thead><tr><th>Class</th><th>Only class</th><th>Listed</th><th>What it is'
                f"</th></tr></thead><tbody>{rows}</tbody></table></div>"]

    def premises_section(self):
        c, n = self.census, self.site.num
        rows = "".join(f"<tr><td><code>{esc(p)}</code></td><td class=\"num\">{n(f'premise:{p}')}</td></tr>"
                       for p in c.premises)
        unclassified = (f" {n('unclassified')} conditional names have an unclassified claim and no premise."
                        if self.site.facts["unclassified"] else "")
        return ['<h2 id="conditional">Which premises still need proofs?</h2>',
                f"<p>{n('premised')} conditional functions list at least one premise. "
                f"A function can appear in several rows.{unclassified}</p>",
                '<table class="t"><thead><tr><th>Premise</th><th>Conditional names</th></tr></thead>'
                f"<tbody>{rows}</tbody></table>"]

    def why(self, r):
        """What a name's line on its group page says after the name, as HTML."""
        code = lambda items: ", ".join(f"<code>{esc(i)}</code>" for i in items)
        said = []
        if r.now == "red":
            said.append(" + ".join(f"<code>{esc(b)}</code>" for b in r.blockers) if r.blockers else esc(r.reason))
        elif r.now == "conditional":
            names = sorted({premise_name(p) for p in r.premises})
            said.append(code(names) if names else "an unclassified claim")
        elif r.now == "initializers":
            said.append(self.long(r.now))
        elif r.now == "assumed":
            said.append("assumes " + code(r.assumptions))
        elif r.now in ("missing", "unreported"):
            said.append(esc(self.label(r.now)))
        if r.now == "green" and r.given == "1":
            said.append("assumes that closures passed in as arguments run correctly"
                        + (", with a second claim for closures of certified functions" + SECOND_CLAIM.get(r.callbacks, "")
                           if r.worlds == "1" else ""))
        if r.level3:
            said.append("Level 2 · Lean source → C")
        elif r.now == "green":
            said.append("Level 1 · Optimized Lean → C")
        if r.nolevel3:
            said.append(f"no Lean source → C proof for {esc(NO_LEVEL3[r.nolevel3])}")
        if r.memory:
            said.append("memory premises")
        if r.dec19 != r.now:
            said.append(f"December 19: {esc(DEC19_LABELS[r.dec19].format(lean=self.lean))}")
        return "; ".join(s for s in said if s)

    def entry(self, r):
        why = self.why(r)
        return (f'<li class="{r.now}" id="{esc(r.name)}"><code>{esc(r.name)}</code>'
                + f' <span class="verdict">{esc(self.label(r.now))}</span>'
                + (f' <span class="why">{why}</span>' if why else "") + "</li>")

    def groups(self):
        c = self.census
        for g, modules in sorted(c.groups.items()):
            prefix = f"g:{g}:"
            parts = [f'<p class="crumb"><a href="progress.html">Coverage</a> · <a href="progress.html#areas">'
                     f"{esc(area(g))}</a></p>",
                     f'<h1 class="page-title">{esc(g)}</h1>',
                     f'<div class="overall">{self.site.bar(prefix, big=True)}'
                     f'<p class="overall-n">{self.site.pct(prefix + "green", prefix + "names")} green · '
                     f"{self.site.num(prefix + 'names')} names · {self.site.num(prefix + 'modules')} "
                     f"module{'s' if len(modules) > 1 else ''} · {esc(day(self.census_date))}</p>{self.site.legend()}</div>",
                     "<p>Select a module to see each function’s result. "
                     '<a href="progress.html#categories">Read the verdicts</a>.</p>',
                     f'<div class="scroll"><table class="t">{self.counts_head("Module")}<tbody>'
                     + "".join(self.counts_row(f"m:{m}:", f'<a href="#module-{esc(m)}"><code>{esc(m)}</code></a>')
                               for m in modules) + "</tbody></table></div>"]
            for m in modules:
                rows = sorted(c.by_module[m], key=lambda r: (ORDER.index(r.now), r.name))
                parts.append(f'<section class="module" id="module-{esc(m)}"><h2><code>{esc(m)}</code>'
                             f'{self.site.bar(f"m:{m}:")}<span class="cnt">{self.site.num(f"m:{m}:names")} names'
                             f'</span></h2><ul class="fns">{"".join(self.entry(r) for r in rows)}</ul></section>')
            self.add(self.group_page(g), g, "\n".join(parts), wide=True)

    def never(self):
        c, n = self.census, self.site.num
        parts = ['<p class="crumb"><a href="progress.html">Coverage</a></p>',
                 '<h1 class="page-title">Excluded names</h1>',
                 '<p class="page-sub">Which names have no compiled function to check?</p>',
                 f"<p>{n('never')} names have no declaration or no code of their own on Lean {esc(self.lean)}. "
                 f"We exclude them from coverage. Functions still awaiting a proof count toward coverage. "
                 f'<a href="{self.blob("audit/never/names.tsv")}">The list in the repository</a> has the evidence for '
                 "each name and a command that checks it.</p>"]
        for why, text in WHY.items():
            by_module = defaultdict(list)
            for r in c.never:
                if r.why == why:
                    by_module[r.module].append(r)
            parts.append(f'<h2 id="{why.replace(" ", "-")}">{esc(cap(why))} '
                         f'<span class="cnt">{n("never:" + why)}</span></h2><p>{esc(text.format(lean=self.lean))}.</p>')
            for m in sorted(by_module):
                items = "".join(f'<li class="never" id={quote(r.name)}><code>{esc(r.name)}</code> '
                                f'<span class="why">{esc(r.reason.split(": ", 1)[1])}</span></li>'
                                for r in sorted(by_module[m], key=lambda r: r.name))
                parts.append(f'<h3><code>{esc(m)}</code></h3><ul class="fns">{items}</ul>')
        rows = [r for r in c.rows if r.nolevel3]
        items = "".join(f'<li class="{r.now}"><a href="{self.name_link(r.name)}"><code>{esc(r.name)}</code></a> '
                        f'<span class="why">{esc(NO_LEVEL3[r.nolevel3])}</span></li>'
                        for r in sorted(rows, key=lambda r: (r.nolevel3, r.name)))
        parts.append(f'<h2 id="level3">Eligible names without a usable source equation <span class="cnt">{n("nolevel3")}</span></h2>'
                     f"<p>These names count as green or assumed. CertiLean cannot unfold the opaque and partial "
                     f"definitions here. Lean disallows references to unsafe declarations in a theorem.</p>"
                     f'<ul class="fns">{items}</ul>')
        self.add("never.html", "Excluded names", "\n".join(parts), wide=True)

    def changes(self):
        c, n = self.census, self.site.num
        parts = ['<p class="crumb"><a href="progress.html">Coverage</a></p>',
                 '<h1 class="page-title">Since December 19</h1>',
                 f'<p class="page-sub">The {n("changed")} names whose category changed between the census of '
                 f"December 19 and the census of {esc(day(self.census_date))}.</p>"]
        for (old, now), _ in sorted(c.transitions.items(), key=lambda kv: (-kv[1], kv[0])):
            rows = sorted((r for r in c.rows if r.dec19 == old and r.now == now), key=lambda r: r.name)
            items = "".join(f'<li class="{r.now}"><a href="{self.name_link(r.name)}"><code>{esc(r.name)}</code></a>'
                            "</li>" for r in rows)
            parts.append(f'<h2 id="{old}-{now}">{esc(DEC19_LABELS[old].format(lean=self.lean))} → '
                         f'{esc(DEC19_LABELS.get(now, now).format(lean=self.lean))} '
                         f'<span class="cnt">{n(f"t:{old}:{now}")}</span></h2><ul class="fns">{items}</ul>')
        self.add("changes.html", "Since December 19", "\n".join(parts), wide=True)

    def index_of_names(self):
        by_letter = defaultdict(list)
        for r in self.census.all:
            by_letter[letter(r.name)].append(r)
        letters = sorted(by_letter, key=lambda l: (l == "other", l))
        if "A" not in by_letter:
            raise ValueError("no name under A, which progress.html links to")
        for l in letters:
            here = {x: ' class="here"' if x == l else "" for x in letters}
            nav = " ".join(f'<a href="names-{x}.html"{here[x]}>{x}</a>' for x in letters)
            rows = sorted(by_letter[l], key=lambda r: (bare(r.name).lower(), r.name))
            items = "".join(f'<li class="{r.now}"><a href="{self.name_link(r.name)}"><code>{esc(r.name)}</code></a> '
                            f'<span class="why">{esc(self.label(r.now))}</span></li>' for r in rows)
            body = ('<p class="crumb"><a href="progress.html">Coverage</a></p>'
                    f'<h1 class="page-title">Names: {l}</h1>'
                    '<p class="page-sub">Each name in the census, by its first letter after <code>Std.</code> and '
                    "<code>_private</code> prefixes.</p>"
                    f'<p class="letters">{nav}</p><ul class="fns">{items}</ul>')
            self.add(f"names-{l}.html", f"Names: {l}", body, wide=True)

    def copy_fonts(self, to):
        refs = [self.fonts] if self.fonts else ["origin/gh-pages", "public/gh-pages"]
        for ref in refs:
            try:
                names = git(self.repo, "ls-tree", "--name-only", f"{ref}:assets/fonts").split("\n")
            except subprocess.CalledProcessError:
                continue
            to.mkdir(parents=True, exist_ok=True)
            for name in names:
                blob = subprocess.run(["git", "-C", str(self.repo), "cat-file", "blob", f"{ref}:assets/fonts/{name}"],
                                      check=True, capture_output=True).stdout
                (to / name).write_bytes(blob)
            return
        raise ValueError(f"no assets/fonts in {' or '.join(refs)}: fetch the gh-pages branch or pass --fonts")

    def build(self, out):
        out = Path(out)
        if out.exists():
            shutil.rmtree(out)
        (out / "assets").mkdir(parents=True)
        self.index()
        self.template("how.html", "How it works")
        self.template("assembly.html", "Lean source → assembly")
        self.template("start.html", "Get started")
        self.compare()
        self.roadmap()
        self.progress(out)
        self.source_proofs()
        self.groups()
        self.never()
        self.changes()
        self.index_of_names()
        extra = {}
        if self.reference:
            extra["reference"] = self.reference.write(self.site, out)
        if self.site.interactive:
            letters = sorted({letter(r.name) for r in self.census.all})
            self.add("search.html", "Search", reference.search_page(self.site.api, letters), wide=True)
            extra["search"] = reference.write_json(out / "search.json", reference.search_data(self, self.reference))
        for name, html in self.pages.items():
            (out / name).write_text(html, encoding="utf-8")
        shutil.copytree(HERE / "assets", out / "assets", dirs_exist_ok=True,
                        ignore=None if self.site.interactive else shutil.ignore_patterns("*.js"))
        self.copy_fonts(out / "assets" / "fonts")
        shutil.copyfile(self.tsv, out / "census.tsv")
        (out / ".nojekyll").write_text("")
        (out / "census.json").write_text(json.dumps(
            {**extra, "census": self.census_commit, "date": self.census_date, "commit": self.commit, "lean": self.lean,
             "sha256": hashlib.sha256((out / "census.tsv").read_bytes()).hexdigest()},
            indent=1) + "\n")
        return out


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--tsv", required=True, help="census-match.py --tsv output, with the detail columns")
    parser.add_argument("--census-commit", required=True, help="the commit the census measured")
    parser.add_argument("--out", required=True, help="the directory to write the site to (replaced)")
    parser.add_argument("--repo", default=str(HERE.parent.parent), help="the repository (default: this checkout)")
    parser.add_argument("--commit", help="the commit the pages link to (default: the repository's HEAD)")
    parser.add_argument("--fonts", help="the branch of the published site to take the fonts from")
    parser.add_argument("--api", help="compiled Lean export directory generated by api.py")
    parser.add_argument("--interactive", action="store_true", help="enable keyboard search and graph controls")
    args = parser.parse_args(argv)
    out = Build(args.repo, args.tsv, args.census_commit, args.commit, args.fonts,
                api_dir=args.api, interactive=args.interactive).build(args.out)
    print(f"wrote {len(list(out.glob('*.html')))} pages to {out}", file=sys.stderr)


if __name__ == "__main__":
    main()
