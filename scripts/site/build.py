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
from collections import Counter, defaultdict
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
import layout
import snapshot
from layout import HERE, REPO, Site, esc
from markdown import Renderer
from model import (BOUNDARIES, LIBRARIES, inventory, CATEGORIES, COLUMNS, COLUMN_TITLES, LONG, NEVER, EQUATIONS, SHORT, WHY, Census,
                   area, document, lean_version, premise_name, read_rows, source_facts, witness_targets)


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
        self.lean = lean_version(self.repo, self.commit)
        self.tsv = Path(tsv)
        rows = read_rows(self.tsv)
        data = inventory(self.tsv, rows)
        if data and (self.census_commit != data["commit"] or self.lean != data["lean"]):
            raise ValueError("Coverage and source revision or toolchain disagree")
        targets = witness_targets(self.repo, self.commit)
        self.census = Census(rows, data, targets=targets)
        facts = dict(self.census.facts)
        facts.update(source_facts(self.repo, json.loads((HERE / "sources.json").read_text()), self.commit))
        if len(targets) != facts["src:witness_targets"]:
            raise ValueError("Assembly target count disagrees with the assembly package")
        self.reference = None
        if api_dir:
            self.reference = reference.Reference(api.read_export(api_dir, self.repo, self.commit))
        self.site = Site(self.commit, self.lean, facts, interactive=interactive, api=bool(api_dir))
        self.classes = json.loads((HERE / "classes.json").read_text())
        counts = Counter(r.name for r in rows)
        self.ambiguous = {n for n in counts if counts[n] > 1}
        self.names = {r.name: r for r in rows if r.name not in self.ambiguous}
        self.targets = {(r.module, r.name): r for r in rows}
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
        return layout.report_page(group)

    def anchor(self, row):
        """Keep ordinary links short. Executables can share a declaration name."""
        return f"{row.module}/{row.name}" if row.name in self.ambiguous else row.name

    def name_link(self, row):
        page = "never.html" if row.now in NEVER else self.group_page(self.census.group_of[row.module])
        return f"{page}#{esc(self.anchor(row))}"

    def example(self, name):
        """Show the exact copyable block from the quick start or full guide at the documentation revision."""
        readme = "\n".join(document(self.repo, self.commit, path) for path in ("README.md", "docs/GUIDE.md"))
        blocks = re.findall(rf"^<!-- example {re.escape(name)} -->\n```\w+\n(.*?)\n```$", readme, re.M | re.S)
        if len(blocks) != 1:
            raise ValueError(f"expected one README example named {name}")
        code = esc(blocks[0])
        if name.endswith(".lean"):
            code = re.sub(r"^(import|open|theorem|def|example|certilean|certilean_everywhere|#certilean|#eval|#check|#print axioms)\b",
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
                return self.name_link(self.names[arg])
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
                f"and {n('memory')} have extra memory conditions. Both conditions occur on {n('both')} "
                f"functions. Neither flag appears on {n('neither')}. Other input and runtime conditions still apply.</p>"
                + worlds)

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
        facts = self.census.facts
        bodies = facts["lib:All:bodies"]
        covered = (bodies and bodies == facts["lib:All:optimized"] and not facts["unmeasured"])
        scope = "every Lean body" if covered else (
            f'{self.site.num("lib:All:optimized")} of {self.site.num("lib:All:bodies")} Lean bodies')
        blocks = {"bodies": scope}
        for name in ("goals", "replacement", "timing", "paired"):
            svg = document(self.repo, self.commit, f"audit/decide/native/{name}.svg")
            blocks[name] = self.plot(name, svg)
        body = self.fill((HERE / "pages/index.html").read_text(), blocks)
        self.add("index.html", "CertiLean", body, wide=True)

    def census_link(self):
        return f'<a href="{REPO}/commit/{self.census_commit}"><code>{self.census_commit[:7]}</code></a>'

    def template(self, name, title, wide=False, extra=None):
        blocks = {"lean": esc(self.lean), **(extra or {})}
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

    def level_shares(self):
        """Compare three proof scopes over the same Lean bodies in each library."""
        rows = []
        for name in (*LIBRARIES, "All"):
            prefix = f"lib:{name}:"
            cells = "".join(f'<td class="num">{self.site.pct(prefix + k, prefix + "bodies")}</td>'
                            for k in ("optimized", "sourceBodies", "assembly"))
            rows.append(f'<tr><th scope="row">{name}</th>{cells}</tr>')
        return ('<table class="t level-share" aria-label="Share of Lean bodies with a proof at each level">'
                '<thead><tr><th scope="col">Library</th>'
                '<th scope="col">Level 1<span>Optimized Lean → C</span></th>'
                '<th scope="col">Level 2<span>Lean source → C</span></th>'
                '<th scope="col">Level 3<span>Lean source → x86-64</span></th>'
                '</tr></thead><tbody>' + "".join(rows) + '</tbody></table>')

    def libraries(self, *, entries=False):
        """Display levels over all entries or separate Lean bodies from external calls."""
        if entries:
            labels = ("Library", "Lean bodies", "Level 1 proofs", "Level 2 proofs", "Level 3 calls by function",
                      "Require imports", "External symbols", "With proofs")
            keys = ("bodies", "optimized", "sourceBodies", "assembly", "imports", "externals", "implemented")
        else:
            labels = ("Library", "Modules", "Entries", "Certified", "Level 1 · optimized", "Level 2 · source", "Green", "Blocked")
            keys = ("modules", "names", "certificates", "refines", "source", "green", "red")
        rows = []
        for name in (*LIBRARIES, "All"):
            cells = "".join(f'<td class="num">{self.site.num(f"lib:{name}:{k}")}</td>' for k in keys)
            rows.append(f'<tr><th scope="row">{name}</th>{cells}</tr>')
        head = "".join(f'<th scope="col">{label}</th>' for label in labels)
        return ('<div class="scroll"><table class="t"><thead><tr>' + head + "</tr></thead><tbody>"
                + "".join(rows) + "</tbody></table></div>")

    def progress(self, out):
        n = self.site.num
        chart = snapshot.figure(self.census.facts.__getitem__, self.census.area_modules, self.census_commit)
        download = (' · <a href="inventory.json">Module inventory</a>'
                    if self.census.inventory else "")
        parts = ['<h1 class="page-title">Lean toolchain coverage</h1>',
                 f'<p class="page-sub">Lean {esc(self.lean)} · Share of compiled Lean functions at each level</p>',
                 self.level_shares(),
                 '<p>Each column uses the same set of Lean bodies. Level 1 and Level 2 include proofs with '
                 'conditions. Level 3 counts a function once if at least one call has a checked x86-64 proof.</p>',
                 '<p><a href="#categories">Proof conditions</a> · <a href="source.html">Source proofs</a> · '
                 '<a href="assembly.html">Assembly proofs</a> · <a href="#graph">Dependencies</a></p>',
                 '<details id="targets"><summary>Function counts and external calls</summary>',
                 f'<p>Measured revision {self.census_link()}{download}</p>',
                 '<p>Init supplies the core library. Std is the standard library. Lean includes the elaborator, '
                 'tactics and compiler. Lake builds packages. Tools includes the standalone drivers and '
                 'exporters shipped with Lean.</p>', self.libraries(),
                 f'<p><strong>{self.site.pct("green", "names")} of {n("names")} entries are green.</strong> '
                 f'Of these, {n("green_source")} have a source proof.</p>',
                 ('<p>The following number of entries remains unmeasured in this selection · ' + n("unmeasured") + '</p>'
                  if self.census.facts["unmeasured"] else ""),
                 '<p>Each entry has a compilation target. Certified counts entries with a checked theorem, '
                 'including proofs with open premises. Green allows documented input, memory, runtime and '
                 'callback conditions. Blocked means the checker could not produce a certificate.</p>',
                 '<h2>What did the compiler emit?</h2>',
                 f'<p>Level 1 covers {n("lib:All:optimized")} of {n("lib:All:bodies")} Lean bodies. '
                 f'For {n("lib:All:imports")} of those proofs, the caller is checked separately. '
                 'Each imported operation still needs a proof that it implements the stated contract. '
                 'These results count as conditional.</p>', self.libraries(entries=True),
                 '<p>The compiler can also call an external symbol directly. Its implementation lives '
                 'in a C header or a linked library. We track proofs about those operations separately '
                 'and keep unresolved symbols in the overall count. '
                 '<a href="externals.html">See each unresolved call and its implementation</a>.</p>',
                 '<p>The proof columns overlap. A function can have both proofs, or a source proof that '
                 'goes directly to C. A certificate about compilation does not establish that a tactic '
                 'solves every goal or that Lake chose the right files to rebuild.</p>',
                 '</details><dl class="levels">',
                 '<dt>Level 1 · Optimized Lean → C</dt>',
                 f'<dd>{n("refines")} refinement results. For compiled calls, C can match each terminating run '
                 'of optimized Lean under the theorem’s conditions. For static values the theorem covers '
                 'their placement in memory. A header entry checks the named runtime operation.</dd>',
                 '<dt>Level 2 · Lean source → C</dt>',
                 f'<dd><a href="source.html">{n("source")} functions</a> have a proof that the C terminates '
                 'and returns the result of the original Lean definition on every input covered by the proof.</dd>',
                 '<dt id="assembly-coverage">Level 3 · Lean source → assembly</dt>',
                 f'<dd>Lean checked selected calls to {n("src:witness_targets")} toolchain functions in the '
                 '<a href="assembly.html">assembly model</a>. For other inputs, the theorem requires successful '
                 'compilation. The bubble sort comparison proves that step for every pair of inputs.</dd></dl>',
                 '<h2>Coverage by library area</h2>',
                 '<p>We count each function once. Dark green marks functions with a Level 2 proof. '
                 'Assembly proofs are separate.</p>', self.plot("coverage", chart),
                 '<div class="overall">', self.site.bar("", big=True), self.site.legend(), "</div>",
                 '<p><a href="names/A.html">Find a function</a> · <a href="source.html">See Level 2 functions</a> · '
                 '<a href="#areas">Browse by area</a> · '
                 '<a href="#graph">See dependencies</a> · <a href="census.tsv">Download coverage</a></p>',
                 '<h2 id="categories">Reading the results</h2>', self.categories_table(), self.green_conditions(),
                 f'<p>See <a href="never.html">{n("never")} declarations without separate code</a>. '
                 'They stay searchable and are outside the proof totals.</p>']
        parts += self.assumptions_section()
        parts += self.source_section()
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
        rows = ['<h2 id="source-c">Level 2 · Lean source → C</h2>',
                f'<p>Of the {n("source")} source proofs, {n("direct")} have no separate Level 1 theorem. '
                f'{n("every")} hold at every runtime interface. The others use the runtime named in the '
                'statement, such as a dispatcher for particular primitive operations. Each result lists '
                'its argument representations and its result representation.</p>',
                '<p><a href="source.html">Browse source proofs and their conditions</a>.</p>']
        if self.census.facts["equation"]:
            rows.append(f'<p><a href="never.html#source">{n("equation")} definitions</a> lack a source equation.</p>')
        return rows

    def source_proofs(self):
        """Index every statement of total correctness, keeping the conditions one click away."""
        by_area = defaultdict(list)
        for row in self.census.rows:
            if row.source:
                by_area[area(row.module)].append(row)
        areas = sorted(by_area)
        parts = ['<p class="crumb"><a href="progress.html">Coverage</a></p>',
                 '<h1 class="page-title">Level 2 · Lean source → C</h1>',
                 '<p class="page-sub">Lean toolchain · '
                 f'{self.census_link()}</p>',
                 '<p>For each name here, the modeled C call terminates and returns the Lean result for '
                 'every represented input under the stated conditions. Choose a function to see its verdict. '
                 'Check the <a href="how.html#verdicts">runtime and caller conditions</a> before using the proof. A <a href="assembly.html#bridge">Level 3 proof</a> also checks a specific compilation to assembly.</p>',
                 '<nav class="letters" aria-label="Areas">' +
                 "".join(f'<a href="#area-{esc(a)}">{esc(a)}</a>' for a in areas) + "</nav>"]
        for a in areas:
            links = "".join(f'<li class="{r.now}"><a href="{self.name_link(r)}"><code>{esc(r.name)}</code></a></li>'
                            for r in sorted(by_area[a], key=lambda r: (r.name, r.module)))
            parts.append(f'<h2 id="area-{esc(a)}">{esc(a)} '
                         f'<span class="cnt">{self.site.num(f"a:{a}:source")}</span></h2>'
                         f'<ul class="fns">{links}</ul>')
        self.add("source.html", "Lean source → C proofs", "\n".join(parts), wide=True)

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
        if r.given == "1":
            said.append("assumes that closures passed in as arguments run correctly"
                        + (", with a second claim for closures of certified functions" + SECOND_CLAIM.get(r.callbacks, "")
                           if r.worlds == "1" else ""))
        if r.level1:
            if r.fragment == "groundConstant":
                said.append("Level 1 · static C value")
            elif r.header:
                said.append("Level 1 · header operation")
            else:
                said.append("Level 1 · Optimized Lean → C")
        if r.source:
            said.append("Level 2 · Lean source → C")
        if r.equation:
            said.append(f"no Lean source → C proof for {esc(EQUATIONS[r.equation])}")
        if r.memory:
            said.append("memory premises")
        return " · ".join(s for s in said if s)

    def evidence(self, row):
        """Show constraints without making a reader unpack the report."""
        fields = [
            ("External symbol", row.externSymbol), ("Reported theorem", row.theorem),
            ("Level 1 theorem", row.bodyRefinement), ("Level 1 scope", row.bodyScope),
            ("Level 1 premises", " · ".join(row.bodyPremises)), ("Level 2 theorem", row.sourceTheorem),
            ("Runtime", row.runtime), ("Arguments", ", ".join(row.inputs)),
            ("Result", row.output),
            ("Premises", " · ".join(row.premises)), ("Assumptions", " · ".join(row.assumptions)),
            ("Reason", row.reason), ("Level 2", "" if row.source else row.totalReason),
        ]
        details = "".join(f'<dt>{k}</dt><dd><code>{esc(v)}</code></dd>' for k, v in fields if v)
        if row.boundary:
            heading = esc(BOUNDARIES[row.boundary][0])
            details += f'<dt>Implementation</dt><dd><a href="externals.html#{row.boundary}">{heading}</a>'
            provider = self.implementation(row)
            details += (f" · {provider}" if provider else "") + "</dd>"
        for heading, constraints in (("Input conditions", row.domains), ("Level 1 inputs", row.bodyDomains)):
            if not constraints:
                continue
            domains = self.census.inventory["domains"]
            refs = []
            for key in constraints:
                title = domains[key].partition(":")[0]
                label = title if len(title) <= 64 else title[:63] + "…"
                refs.append(f'<a href="conditions.html#{esc(key)}">{esc(label)}</a>')
            details += f'<dt>{heading}</dt><dd>' + " · ".join(refs) + "</dd>"
        if row.retry:
            details += f'<dt>Follow-up proof</dt><dd>{self.report_link(row.module, "retries")}</dd>'
        if not details:
            return ""
        return ('<details class="evidence"><summary>Proof and conditions</summary>'
                f'<dl>{details}</dl></details>')

    @staticmethod
    def report_link(module, folder="reports"):
        path = module.replace(".", "/")
        return f'<a href="{folder}/{esc(path)}.json.xz">Module report (JSON, xz)</a>'

    def report(self, module):
        if not self.census.inventory:
            return ""
        trust = self.census.inventory["modules"][module]["compilerTrust"]
        note = ""
        if trust:
            note = " · Compiler dependencies beyond the standard axioms: " + ", ".join(map(esc, trust))
        return f'<p>{self.report_link(module)}{note}</p>'

    def entry(self, r):
        why = self.why(r)
        return (f'<li class="{r.now}" id="{esc(self.anchor(r))}"><code>{esc(r.name)}</code>'
                + f' <span class="verdict">{esc(self.label(r.now))}</span>'
                + (f' <span class="why">{why}</span>' if why else "") + self.evidence(r) + "</li>")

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
                     f"module{'s' if len(modules) > 1 else ''} · {self.census_link()}</p>{self.site.legend()}</div>",
                     "<p>Select a module to see each function’s result. "
                     '<a href="progress.html#categories">Read the verdicts</a>.</p>',
                     f'<div class="scroll"><table class="t">{self.counts_head("Module")}<tbody>'
                     + "".join(self.counts_row(f"m:{m}:", f'<a href="#module-{esc(m)}"><code>{esc(m)}</code></a>')
                               for m in modules) + "</tbody></table></div>"]
            for m in modules:
                rows = sorted(c.by_module[m], key=lambda r: (ORDER.index(r.now), r.name))
                parts.append(f'<section class="module" id="module-{esc(m)}"><h2><code>{esc(m)}</code>'
                             f'{self.site.bar(f"m:{m}:")}<span class="cnt">{self.site.num(f"m:{m}:names")} names'
                             f'</span></h2>{self.report(m)}<ul class="fns">{"".join(self.entry(r) for r in rows)}</ul></section>')
            self.add(self.group_page(g), g, "\n".join(parts), wide=True)

    def implementation(self, row):
        """Link the provider separately from a declaration using its C name."""
        if not row.provider:
            return esc(row.providerError)
        label = f"<code>{esc(row.provider)}</code>"
        target = self.targets.get((row.providerModule, row.provider))
        return f'<a href="{self.name_link(target)}">{label}</a>' if target else label

    def externals(self):
        n = self.site.num
        parts = ['<p class="crumb"><a href="progress.html#targets">Coverage</a></p>',
                 '<h1 class="page-title">External calls awaiting proofs</h1>',
                 f'<p>{n("unprovedexterns")} declarations call an external symbol for which CertiLean '
                 'has no certificate. Lean emits a call instead of a function body. A caller can still '
                 'have a proof under a contract for the call.</p>']
        for kind, (label, detail) in BOUNDARIES.items():
            rows = [r for r in self.census.rows if r.boundary == kind]
            if not rows:
                continue
            third = "Reason" if kind == "mismatch" else "Lean implementation"
            linked = kind in ("export", "forwarder", "mismatch")
            heading = f"<th>{third}</th>" if linked else ""
            parts += [f'<h2 id="{kind}">{esc(label)} <span class="cnt">{n("boundary:" + kind)}</span></h2>',
                      f"<p>{esc(detail)}</p>",
                      '<div class="scroll"><table class="t"><thead><tr><th>Declaration</th>'
                      f'<th>C symbol</th>{heading}</tr></thead><tbody>']
            for row in sorted(rows, key=lambda r: (r.name, r.module)):
                extra = f"<td>{self.implementation(row)}</td>" if linked else ""
                parts.append(f'<tr><td><a href="{self.name_link(row)}"><code>{esc(row.name)}</code></a></td>'
                             f'<td><code>{esc(row.externSymbol)}</code></td>{extra}</tr>')
            parts.append("</tbody></table></div>")
        self.add("externals.html", "External calls awaiting proofs", "\n".join(parts), wide=True)

    def never(self):
        c, n = self.census, self.site.num
        parts = ['<p class="crumb"><a href="progress.html">Coverage</a></p>',
                 '<h1 class="page-title">Declarations without a compilation target</h1>',
                 '<p class="page-sub">Which names have no compiled function to check?</p>',
                 f"<p>{n('never')} declarations have no separate body to check on Lean {esc(self.lean)}. "
                 "They stay in the inventory. Every compilation target still awaiting a proof counts "
                 'toward coverage. <a href="census.tsv">Download all entries</a>.</p>']
        for why, text in WHY.items():
            by_module = defaultdict(list)
            for r in c.never:
                if r.why == why:
                    by_module[r.module].append(r)
            if not by_module:
                continue
            parts.append(f'<h2 id="{why.replace(" ", "-")}">{esc(cap(why))} '
                         f'<span class="cnt">{n("never:" + why)}</span></h2><p>{esc(text.format(lean=self.lean))}.</p>')
            for m in sorted(by_module):
                items = "".join(f'<li class="never" id={quote(self.anchor(r))}><code>{esc(r.name)}</code> '
                                f'<span class="why">{esc(r.reason.split(": ", 1)[1])}</span></li>'
                                for r in sorted(by_module[m], key=lambda r: r.name))
                parts.append(f'<h3><code>{esc(m)}</code></h3>{self.report(m)}<ul class="fns">{items}</ul>')
        rows = [r for r in c.rows if r.equation]
        items = "".join(f'<li class="{r.now}"><a href="{self.name_link(r)}"><code>{esc(r.name)}</code></a> '
                        f'<span class="why">{esc(EQUATIONS[r.equation])}</span></li>'
                        for r in sorted(rows, key=lambda r: (r.equation, r.name)))
        parts.append(f'<h2 id="source">Compilation targets without a usable source equation <span class="cnt">{n("equation")}</span></h2>'
                     f"<p>These entries count toward coverage. CertiLean cannot unfold the opaque and partial "
                     f"definitions here. Lean disallows references to unsafe declarations in a theorem.</p>"
                     f'<ul class="fns">{items}</ul>')
        self.add("never.html", "Declarations without a compilation target", "\n".join(parts), wide=True)

    def index_of_names(self):
        by_letter = defaultdict(list)
        for r in self.census.all:
            by_letter[letter(r.name)].append(r)
        letters = sorted(by_letter, key=lambda l: (l == "other", l))
        if "A" not in by_letter:
            raise ValueError("no name under A, which progress.html links to")
        for l in letters:
            here = {x: ' class="here"' if x == l else "" for x in letters}
            nav = " ".join(f'<a href="names/{x}.html"{here[x]}>{x}</a>' for x in letters)
            rows = sorted(by_letter[l], key=lambda r: (bare(r.name).lower(), r.name))
            items = "".join(f'<li class="{r.now}"><a href="{self.name_link(r)}"><code>{esc(r.name)}</code></a> '
                            f'<span class="why">{esc(self.label(r.now))}</span></li>' for r in rows)
            body = ('<p class="crumb"><a href="progress.html">Coverage</a></p>'
                    f'<h1 class="page-title">Names: {l}</h1>'
                    '<p class="page-sub">Each name in the census, by its first letter after <code>Std.</code> and '
                    "<code>_private</code> prefixes.</p>"
                    f'<p class="letters">{nav}</p><ul class="fns">{items}</ul>')
            self.add(f"names/{l}.html", f"Names: {l}", body, wide=True)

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
        if self.census.inventory:
            domains = self.census.inventory["domains"]
            terms = [f'<li id="{esc(k)}"><code>{esc(v)}</code></li>'
                     for k, v in sorted(domains.items(), key=lambda item: item[1])]
            self.add("conditions.html", "Input conditions",
                     '<h1 class="page-title">Input conditions</h1><p>Each constraint belongs to the '
                     'claims that link here. A function can require several at once.</p>'
                     f'<ul class="fns">{"".join(terms)}</ul>', wide=True)
        self.groups()
        self.never()
        self.externals()
        self.index_of_names()
        extra = {}
        if self.reference:
            extra["reference"] = self.reference.write(self.site, out)
        if self.site.interactive:
            letters = sorted({letter(r.name) for r in self.census.all})
            self.add("search.html", "Search", reference.search_page(self.site.api, letters), wide=True)
            extra["search"] = reference.write_json(out / "search.json", reference.search_data(self, self.reference))
            self.add("404.html", "Page not found",
                     '<h1 class="page-title">Page not found</h1>'
                     '<p>Browse the <a href="progress.html">latest coverage</a> or '
                     '<a href="search.html">search for a function or module</a>.</p>')
        for name, html in self.pages.items():
            layout.write_page(out, name, html.encode("utf-8"))
        shutil.copytree(HERE / "assets", out / "assets", dirs_exist_ok=True,
                        ignore=None if self.site.interactive else shutil.ignore_patterns("*.js"))
        self.copy_fonts(out / "assets" / "fonts")
        snapshots = snapshot.outputs(self.census.facts, self.census.area_modules, self.census_commit, self.lean)
        for path, data in snapshots.items():
            (out / path).parent.mkdir(parents=True, exist_ok=True)
            (out / path).write_text(data, encoding="utf-8")
        shutil.copyfile(self.tsv, out / "census.tsv")
        if self.census.inventory:
            shutil.copyfile(self.tsv.with_name("inventory.json"), out / "inventory.json")
            for folder in ("reports", "retries"):
                if self.tsv.with_name(folder).is_dir():
                    shutil.copytree(self.tsv.with_name(folder), out / folder)
        (out / ".nojekyll").write_text("")
        (out / "census.json").write_text(json.dumps(
            {**extra, "census": self.census_commit, "commit": self.commit, "lean": self.lean,
             "sha256": hashlib.sha256((out / "census.tsv").read_bytes()).hexdigest()},
            indent=1) + "\n")
        return out


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--tsv", required=True, help="coverage table from reports.py")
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
    print(f"wrote {len(list(out.rglob('*.html')))} pages to {out}", file=sys.stderr)


if __name__ == "__main__":
    main()
