"""Builds the public site from a census.

    python3 scripts/site/build.py --tsv census.tsv --census-commit 971b193967 --out site/

`--tsv` is the census, a row per name with the columns of `model.FIELDS` (README.md says what they hold); the
site publishes it as census.tsv. Every count on the pages comes from it, from audit/decide (or docs/COVERAGE.md)
and from the documents that `sources.json` names. The pages link into the repository at `--commit`, the
checkout's HEAD by default. The fonts, under the SIL Open Font License, are not in the repository: they come from
`assets/fonts/` of the published site, the branch `--fonts` (`origin/gh-pages` or `public/gh-pages` by default).
`check.py` checks the result.
"""

import argparse
from collections import Counter, defaultdict
from html import escape
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys

import figures
import graph
from layout import HERE, REPO, Site, esc
from markdown import Renderer, slug
from model import (CATEGORIES, COLUMNS, COLUMN_TITLES, DEC19_LABELS, LONG, NO_LEVEL3, SHORT, Census, area,
                   decide_facts, fmt, lean_version, premise_name, read_rows, source_facts)

MONTHS = ("January", "February", "March", "April", "May", "June", "July", "August", "September", "October",
          "November", "December")
# The order of the names of a module on its group page: what is left first.
ORDER = ("red", "conditional", "assumed", "green", "nocode", "gone", "missing", "unreported")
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
    def __init__(self, repo, tsv, census_commit, commit=None, fonts=None):
        self.repo, self.fonts = Path(repo).resolve(), fonts
        self.commit = commit or git(self.repo, "rev-parse", "HEAD")
        self.census_commit = git(self.repo, "rev-parse", f"{census_commit}^{{commit}}")
        self.census_date = git(self.repo, "show", "-s", "--format=%cs", self.census_commit)
        self.lean = lean_version(self.repo)
        self.tsv = Path(tsv)
        self.census = Census(read_rows(self.tsv))
        self.decide = decide_facts(self.repo)
        facts = dict(self.census.facts)
        facts.update({k: v for k, v in self.decide.items() if k.startswith("decide:")})
        facts.update(source_facts(self.repo, json.loads((HERE / "sources.json").read_text())))
        self.site = Site(self.commit, self.lean, facts)
        self.classes = json.loads((HERE / "classes.json").read_text())
        self.names = {r.name: r for r in self.census.rows}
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
        group = self.census.group_of.get(r.module)
        return f"{self.group_page(group)}#{esc(name)}" if group else f"impossible.html#{esc(name)}"

    def module_link(self, module):
        group = self.census.group_of.get(module)
        return f"{self.group_page(group)}#module-{esc(module)}" if group else f"impossible.html#module-{esc(module)}"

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
            if kind == "block":
                return blocks[arg]
            raise ValueError(f"unknown placeholder {m[0]}")
        return re.sub(r"\{\{(\w+):([^}]*)\}\}", one, text)

    def render(self, path, images=None, anchors=None, skip_title=True, text=None):
        renderer = Renderer(self.site, path, images=images, exists=self.exists, anchors=anchors)
        title, html = renderer.render(text if text is not None else (self.repo / path).read_text(), skip_title)
        if renderer.missing:
            raise ValueError(f"{path} links to {', '.join(sorted(set(renderer.missing)))}, which do not exist")
        return title, html

    def add(self, name, title, body, wide=False):
        self.pages[name] = self.site.page(name, title, body, wide)

    # Pieces.

    def stats(self):
        n = self.site.num
        tiles = (("", "names", "names in Init and Std"),
                 ("", "green", "green: certified, with no premise left"),
                 ("", "assumed", "green under stated assumptions"),
                 ("", "memory", "green entries that list additional memory premises"),
                 ("open", "conditional", "conditional: certified under premises that are left"),
                 ("left", "red", "red: not certified yet"),
                 ("impossible", "impossible", "impossible to verify"),
                 ("", "unmeasured", "not measured"))
        return ('<div class="stats four">' + "".join(
            f'<div class="stat {cls}"><div class="n">{n(key)}</div><div class="l">{esc(label)}</div></div>'
            for cls, key, label in tiles) + "</div>")

    def decide_block(self):
        d, n = self.decide, self.site.num
        source = "audit/decide/README.md" if d["source"].startswith("audit/") else "docs/COVERAGE.md"
        files = ", ".join(f"<code>{esc(f)}</code>" for f in d["open_files"])
        text = (f"<p>We tried <code>certified_decide</code> on {n('decide:goals')} closed goals from "
                f"{n('decide:files')} of Lean's own test files. <strong>{n('decide:proved')} are proved.</strong> ")
        if d["decide:open"]:
            plural = "s" if len(d["open_files"]) > 1 else ""
            text += f"The other {n('decide:open')}, from the test file{plural} {files}, are not. "
            if d.get("decide:impossible"):
                reasons = " ".join(re.sub(r"^IMPOSSIBLE to verify in stock Lean:\s*", "", r) for r in d["reasons"])
                renderer = Renderer(self.site, source)
                text += (f"They are impossible to verify in stock Lean: {renderer.inline(reasons)} ")
        return text + f'<a href="{self.blob(source)}">See the inputs and how they ran</a>.</p>'

    def readme_section(self, heading):
        """The section of the README under `heading`, up to the next heading of its level."""
        text = (self.repo / "README.md").read_text()
        start = text.index(f"## {heading}\n")
        end = text.find("\n## ", start + 3)
        anchors = {f"#{slug(h)}": "assembly.html" for h in ("Down to assembly",)}
        return self.render("README.md", text=text[start:end if end >= 0 else None], skip_title=False,
                           anchors=anchors)[1]

    def complete_syntax(self):
        """The entry point of the README's table that checks the assembly result too."""
        text = (self.repo / "README.md").read_text()
        found = re.findall(r"^\| \[?`(certified_decide [^`]*complete[^`]*)`", text, re.M)
        if len(found) != 1:
            raise ValueError(f"README.md: expected one complete entry point in the table, found {found}")
        return found[0]

    def counts_row(self, prefix, head, extra=""):
        cells = "".join(f'<td class="num">{self.site.num(prefix + c)}</td>' for c, _ in COLUMNS)
        share = self.site.pct(prefix + "green", prefix + "names")
        return (f"<tr><td>{head}</td><td>{self.site.bar(prefix)}</td><td class=\"num\">{share}</td>"
                f'<td class="num">{self.site.num(prefix + "names")}</td>{cells}{extra}</tr>')

    def counts_head(self, first, extra=""):
        return (f"<thead><tr><th>{first}</th><th></th><th>% green</th><th>Names</th>"
                + "".join(f"<th>{esc(COLUMN_TITLES[c])}</th>" for c, _ in COLUMNS) + f"{extra}</tr></thead>")

    def categories_table(self):
        rows = []
        for c in CATEGORIES:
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

    def index(self):
        r = self.names.get("Array.allDiff")
        if r is None or r.now != "red" or not r.reason.startswith("callee: the body validator leaves"):
            raise ValueError("index.html says that the body validator stops on Array.allDiff: update it")
        blocks = {"stats": self.stats(), "decide": self.decide_block(), "date": esc(day(self.census_date)),
                  "census": self.census_link(), "lean": esc(self.lean),
                  "readme-decide": self.readme_section("What does `certified_decide` prove?")}
        body = self.fill((HERE / "pages/index.html").read_text(), blocks)
        self.add("index.html", "CertiLean", body)

    def census_link(self):
        return f'<a href="{REPO}/commit/{self.census_commit}"><code>{self.census_commit[:7]}</code></a>'

    def template(self, name, title, wide=False, extra=None):
        blocks = {"stats": self.stats(), "date": esc(day(self.census_date)), "census": self.census_link(),
                  "lean": esc(self.lean), "complete": esc(self.complete_syntax()), **(extra or {})}
        self.add(name, title, self.fill((HERE / "pages" / name).read_text(), blocks), wide)

    def roadmap(self):
        title, html = self.render("docs/ROADMAP.md")
        body = (f'<h1 class="page-title">{esc(title or "Roadmap")}</h1>\n'
                f'<p class="page-sub">What\'s left, and where to start.</p>\n<div class="roadmap">{html}</div>')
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
                f'<p class="page-sub">Verified compilers and a verified checker: CertiRocq, LeanExe and '
                f'CertiLean.</p>\n{html}')
        self.add("compare.html", "Comparison", body)

    def progress(self, out):
        c, n, f = self.census, self.site.num, self.site.facts
        parts = [f'<h1 class="page-title">Progress</h1>',
                 f'<p class="page-sub">Every name of Init and Std in Lean {esc(self.lean)}, as certify reports it.'
                 f"</p>",
                 f"<p>The census of commit {self.census_link()} ({esc(day(self.census_date))}) checks the "
                 f"{n('names')} names of Init and Std in {n('modules')} modules. <strong>{self.site.pct('green', 'names')} "
                 f"are green</strong>, against {self.site.pct('dec19:green', 'names')} on December 19.</p>",
                 self.stats(), '<div class="overall">', self.site.bar("", big=True), self.site.legend(), "</div>",
                 "<h2 id=\"categories\">What the categories mean</h2>", self.categories_table(),
                 f"<p>Look a name up in the <a href=\"names-A.html\">index of names</a>, or follow an area below to "
                 f"its groups of modules. <a href=\"impossible.html\">The names impossible to verify</a> are listed "
                 f"with their reasons, and <a href=\"changes.html\">the changes since December 19</a> by name. "
                 f'<a href="census.tsv">The census as a table</a> has a row per name.</p>']
        parts += self.assumptions_section()
        parts += self.level3_section()
        parts += self.changes_section()
        parts += self.areas_section()
        parts += self.graph_section(out)
        parts += self.classes_section()
        parts += self.premises_section()
        self.add("progress.html", "Progress", "\n".join(parts), wide=True)

    def assumptions_section(self):
        c, n = self.census, self.site.num
        out = ['<h2 id="assumptions">Green under stated assumptions</h2>']
        if not c.assumptions:
            out.append(f"<p>No result rests on a stated assumption: the {n('green')} green names have no premise "
                       f"left and assume nothing.</p>")
            return out
        out.append(f"<p>{n('assumed')} names are certified with no premise left, under one or more assumptions "
                   f"that the report states. They are counted apart from the {n('green')} green ones. A name can "
                   f"rest on several assumptions.</p>")
        rows = "".join(f"<tr><td><code>{esc(a)}</code></td><td class=\"num\">{n(f'assumption:{a}')}</td>"
                       f"<td class=\"num\">{n(f'assumption:{a}:other')}</td></tr>" for a in c.assumptions)
        out.append('<table class="t"><thead><tr><th>Assumption</th><th>Green under it</th>'
                   f"<th>Other names that state it</th></tr></thead><tbody>{rows}</tbody></table>")
        return out

    def level3_section(self):
        n = self.site.num
        kinds = ", ".join(f"{n(f'nolevel3:{k}')} {k}" for k in NO_LEVEL3)
        return ['<h2 id="level3">Level 3</h2>',
                f"<p>For {n('level3')} green names, certify proves level 3 as well: the C computes the Lean "
                f'definition (<a href="how.html#three-claim-levels">the claim levels</a>). {n("nolevel3")} green '
                f"names are impossible to verify at level 3, because no proof can unfold their definitions: "
                f"{kinds} definitions (<a href=\"impossible.html#level3\">the list</a>).</p>",
                f"<p>{n('memory')} of the green entries list additional memory premises.</p>"]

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
            out.append(f"<p>No name that was green on December 19 lost it ({n('regressions')} regressions).</p>")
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
                f"<p>An area is the first two components of a module's name. Its groups of modules have a page "
                f"each, with every name.</p>",
                f'<div class="scroll"><table class="t areas">{head}<tbody>{"".join(rows)}</tbody></table></div>']

    def graph_section(self, out):
        svg, tsv, arrows, rest = graph.svg(self.census)
        (out / "graph.tsv").write_text(tsv)
        loose = ", ".join(f'<a href="{self.group_page(g)}">{esc(g)}</a>' for g in rest)
        return ['<h2 id="graph">What waits on what</h2>',
                f"<p>A group points to the (at most two) groups that its red and conditional names call most. "
                f"Each group sits above the groups it waits on, so the work at the bottom helps the most. "
                f'Follow a group to its page. <a href="graph.tsv">The arrows as a table</a>.</p>',
                f'<figure class="fig wide"><div class="graphwrap">{svg}</div></figure>',
                f"<p>Groups that wait on no other group, and that no group waits on: {loose}.</p>" if rest else ""]

    def classes_section(self):
        c, n = self.census, self.site.num
        missing = [b for b in c.classes if b not in self.classes["classes"]]
        if missing:
            raise ValueError(f"classes.json: no description of {', '.join(missing)}")
        rows = "".join(f"<tr><td><code>{esc(b)}</code></td><td class=\"num\">{n(f'class:{b}:only')}</td>"
                       f"<td class=\"num\">{n(f'class:{b}:listed')}</td><td>{self.classes['classes'][b]}</td></tr>"
                       for b in c.classes)
        return ['<h2 id="red">What keeps names red</h2>',
                f"<p>For each red name, certify lists the classes of the nodes that its search has no case for "
                f'(<a href="{self.blob(self.classes["source"])}"><code>{esc(self.classes["source"])}</code></a>). '
                f"{n('red:oneclass')} red names have one class only; {n('red:noclass')} have none, and stop for "
                f"another reason that their group page gives.</p>",
                '<table class="t"><thead><tr><th>Class</th><th>Only class</th><th>Listed</th><th>What it is'
                f"</th></tr></thead><tbody>{rows}</tbody></table>"]

    def premises_section(self):
        c, n = self.census, self.site.num
        rows = "".join(f"<tr><td><code>{esc(p)}</code></td><td class=\"num\">{n(f'premise:{p}')}</td></tr>"
                       for p in c.premises)
        unclassified = (f" {n('unclassified')} conditional names have an unclassified claim and no premise."
                        if self.site.facts["unclassified"] else "")
        return ['<h2 id="conditional">What conditional names wait on</h2>',
                f"<p>A conditional name is certified under premises that are left. {n('premised')} conditional "
                f"names list their premises; a name can list several.{unclassified}</p>",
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
        elif r.now == "assumed":
            said.append("assumes " + code(r.assumptions))
        elif r.now in ("nocode", "gone", "missing", "unreported"):
            said.append(esc(self.label(r.now)))
        if r.level3:
            said.append("level 3")
        if r.nolevel3:
            said.append(f"impossible to verify at level 3: {esc(NO_LEVEL3[r.nolevel3])}")
        if r.memory:
            said.append("memory premises")
        if r.dec19 != r.now:
            said.append(f"December 19: {esc(DEC19_LABELS[r.dec19].format(lean=self.lean))}")
        return "; ".join(s for s in said if s)

    def entry(self, r):
        why = self.why(r)
        return (f'<li class="{r.now}" id="{esc(r.name)}"><code>{esc(r.name)}</code>'
                + (f' <span class="why">{why}</span>' if why else "") + "</li>")

    def groups(self):
        c = self.census
        for g, modules in sorted(c.groups.items()):
            prefix = f"g:{g}:"
            parts = [f'<p class="crumb"><a href="progress.html">Progress</a> · <a href="progress.html#areas">'
                     f"{esc(area(g))}</a></p>",
                     f'<h1 class="page-title">{esc(g)}</h1>',
                     f'<div class="overall">{self.site.bar(prefix, big=True)}'
                     f'<p class="overall-n">{self.site.pct(prefix + "green", prefix + "names")} green, of '
                     f"{self.site.num(prefix + 'names')} names in {self.site.num(prefix + 'modules')} "
                     f"module{'s' if len(modules) > 1 else ''}.</p>{self.site.legend()}</div>",
                     f"<p>Each module lists its red names first, with the classes certify reports for them, then the "
                     f"conditional ones with their premises, the green ones, and last the names impossible to verify "
                     f"or not measured. Census of {esc(day(self.census_date))}"
                     f".</p>",
                     f'<table class="t">{self.counts_head("Module")}<tbody>'
                     + "".join(self.counts_row(f"m:{m}:", f'<a href="#module-{esc(m)}"><code>{esc(m)}</code></a>')
                               for m in modules) + "</tbody></table>"]
            for m in modules:
                rows = sorted(c.by_module[m], key=lambda r: (ORDER.index(r.now), r.name))
                parts.append(f'<section class="module" id="module-{esc(m)}"><h2><code>{esc(m)}</code>'
                             f'{self.site.bar(f"m:{m}:")}<span class="cnt">{self.site.num(f"m:{m}:names")} names'
                             f'</span></h2><ul class="fns">{"".join(self.entry(r) for r in rows)}</ul></section>')
            self.add(self.group_page(g), g, "\n".join(parts), wide=True)

    def impossible(self):
        c, n = self.census, self.site.num
        parts = ['<p class="crumb"><a href="progress.html">Progress</a></p>',
                 '<h1 class="page-title">Impossible to verify</h1>',
                 f"<p class=\"page-sub\">Names that no certificate can cover, and why.</p>",
                 f"<p>{n('impossible')} names of the census are impossible to verify: {n('nocode')} have no code of "
                 f"their own, and {n('gone')} don't exist in Lean {esc(self.lean)}. They are not red, and they are "
                 f"not the {n('unmeasured')} names that were not measured.</p>"]
        for cat in ("nocode", "gone"):
            rows = [r for r in c.rows if r.now == cat]
            by_module = defaultdict(list)
            for r in rows:
                by_module[r.module].append(r)
            # A reason that every name of the category has is said once.
            reasons = Counter(r.reason for r in rows)
            common = next(iter(reasons)) if len(reasons) == 1 else ""
            said = f' certify reports for each: “{esc(common)}”.' if common else ""
            parts.append(f'<h2 id="{cat}">{esc(cap(self.label(cat)))} <span class="cnt">{n(cat)}</span></h2>'
                         f"<p>{esc(cap(self.long(cat)))}.{said}</p>")
            for m in sorted(by_module):
                listed = m in c.group_of
                # The names of a module that is not in Lean have no group page: this page is theirs.
                head = (f'<h3><a href="{self.module_link(m)}"><code>{esc(m)}</code></a></h3>' if listed else
                        f'<h3 id="module-{esc(m)}"><code>{esc(m)}</code> (not a module of Lean {esc(self.lean)})</h3>')
                items = "".join(
                    (f'<li class="{r.now}"><a href="{self.name_link(r.name)}"><code>{esc(r.name)}</code></a>' if listed
                     else f'<li class="{r.now}" id={quote(r.name)}><code>{esc(r.name)}</code>')
                    + (f' <span class="why">{esc(r.reason)}</span>' if r.reason and r.reason != common else "")
                    + "</li>"
                    for r in sorted(by_module[m], key=lambda r: r.name))
                parts.append(f'{head}<ul class="fns">{items}</ul>')
        rows = [r for r in c.rows if r.nolevel3]
        items = "".join(f'<li class="{r.now}"><a href="{self.name_link(r.name)}"><code>{esc(r.name)}</code></a> '
                        f'<span class="why">{esc(NO_LEVEL3[r.nolevel3])}</span></li>'
                        for r in sorted(rows, key=lambda r: (r.nolevel3, r.name)))
        parts.append(f'<h2 id="level3">Impossible to verify at level 3 <span class="cnt">{n("nolevel3")}</span></h2>'
                     f"<p>These names are green, but level 3 is out of reach: the kernel can't unfold an opaque, "
                     f"unsafe or partial definition, so no proof can say what it computes.</p>"
                     f'<ul class="fns">{items}</ul>')
        self.add("impossible.html", "Impossible to verify", "\n".join(parts), wide=True)

    def changes(self):
        c, n = self.census, self.site.num
        parts = ['<p class="crumb"><a href="progress.html">Progress</a></p>',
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
        for r in self.census.rows:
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
            body = ('<p class="crumb"><a href="progress.html">Progress</a></p>'
                    f'<h1 class="page-title">Names: {l}</h1>'
                    '<p class="page-sub">Every name of the census, by its first letter after <code>Std.</code> and '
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
        self.template("assembly.html", "Down to assembly")
        self.template("start.html", "Get started")
        self.compare()
        self.roadmap()
        self.progress(out)
        self.groups()
        self.impossible()
        self.changes()
        self.index_of_names()
        for name, html in self.pages.items():
            (out / name).write_text(html, encoding="utf-8")
        shutil.copytree(HERE / "assets", out / "assets", dirs_exist_ok=True)
        self.copy_fonts(out / "assets" / "fonts")
        shutil.copyfile(self.tsv, out / "census.tsv")
        (out / ".nojekyll").write_text("")
        (out / "census.json").write_text(json.dumps(
            {"census": self.census_commit, "date": self.census_date, "commit": self.commit, "lean": self.lean,
             "decide": self.decide["source"]}, indent=1) + "\n")
        return out


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--tsv", required=True, help="census-match.py --tsv output, with the detail columns")
    parser.add_argument("--census-commit", required=True, help="the commit the census measured")
    parser.add_argument("--out", required=True, help="the directory to write the site to (replaced)")
    parser.add_argument("--repo", default=str(HERE.parent.parent), help="the repository (default: this checkout)")
    parser.add_argument("--commit", help="the commit the pages link to (default: the repository's HEAD)")
    parser.add_argument("--fonts", help="the branch of the published site to take the fonts from")
    args = parser.parse_args(argv)
    out = Build(args.repo, args.tsv, args.census_commit, args.commit, args.fonts).build(args.out)
    print(f"wrote {len(list(out.glob('*.html')))} pages to {out}", file=sys.stderr)


if __name__ == "__main__":
    main()
