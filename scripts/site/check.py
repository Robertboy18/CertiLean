"""Checks a built site: its links, and every number on it.

    python3 scripts/site/check.py SITE [--tsv census.tsv] [--repo .]

Links. Every href and src of a page, and every url() of the style sheet, is a file of the site (with the id that
its anchor names), a link into the repository at a commit where the path exists (`git cat-file`; an anchor into a
Markdown file names one of its headings), or a link outside. No page has a script, an `on*` attribute or a
`javascript:` link, and the site has no JavaScript file.

Numbers. Each `<data value data-k>` holds the count of its key and shows it. The counts are recounted here from the
TSV, without model.py; the modules of a group are the ones its page lists, and every module is on one page. The
segments of each bar, the labels of the dependency graph and its arrows (graph.tsv too) are recounted the same way.
Every other number in a page's text (outside code, pre and svg) is one of `FIXED`, or a number of the document
the page shows (`DOCUMENTS`). The counts that come from documents (`src:`) are read as build.py reads them.

Exits with 1 and prints the problems if there are any.
"""

import argparse
import csv
import hashlib
import json
import posixpath
import re
import subprocess
import sys
from collections import Counter, defaultdict
from html.parser import HTMLParser
from pathlib import Path
from urllib.parse import unquote

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from markdown import slug  # noqa: E402
import model  # noqa: E402

REPO = "https://github.com/Robertboy18/CertiLean"
COLUMNS = {"green": ("green",), "initializers": ("initializers",),
           "assumed": ("assumed",), "conditional": ("conditional",), "red": ("red",),
           "unmeasured": ("missing", "unreported")}
CATEGORIES = ("green", "initializers", "assumed", "conditional", "red", "missing", "unreported")
# Names that can never be proved count only under `never` and under `never:<class of the reason>`.
NEVER = ("never",)
# The numbers a page may state in its own words: versions, dates, the claim levels and the examples of the text.
FIXED = {
    "*": {"1", "2", "3", "19", "2026", "2.0"},
    "index.html": {"63", "4", "1998", "2006", "2021", "2024"},
    "how.html": {"3.18"},
    "assembly.html": {"32", "64", "4.35", "4.36"},
    "start.html": {"3.0"},
    "never.html": {"4.35", "4.36"},
}
# The pages that show a document, and the document (the descriptions of the red classes are classes.json's).
DOCUMENTS = {"roadmap.html": ["docs/ROADMAP.md"], "compare.html": ["docs/COMPARISON.md"],
             "index.html": ["README.md"], "progress.html": ["scripts/site/classes.json"]}
NUMBER = re.compile(r"(?<![\w.])\d+(?:[.,]\d+)*(?![\w])")


def script_files(paths):
    """The JavaScript files among `paths`, by suffix."""
    return [p for p in paths if p.suffix in (".js", ".mjs", ".cjs")]


class Page(HTMLParser):
    """The ids, links, data elements, bars and bare text numbers of a page."""

    SKIP = {"code", "pre", "svg", "style", "title", "data"}

    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.ids, self.links, self.data, self.bars, self.text = set(), [], [], [], []
        self.problems, self.stack, self.skip = [], [], 0
        self.bar = None
        self.datum = None

    def handle_starttag(self, tag, attrs):
        a = dict(attrs)
        if tag == "script":
            self.problems.append("a script element")
        for k, v in attrs:
            if k.startswith("on"):
                self.problems.append(f"an {k} attribute")
            if k in ("href", "src") and v and v.strip().lower().startswith("javascript:"):
                self.problems.append("a javascript: link")
        if "id" in a:
            if a["id"] in self.ids:
                self.problems.append(f"the id {a['id']} twice")
            self.ids.add(a["id"])
        for k in ("href", "src"):
            if k in a and tag not in ("svg",):
                self.links.append(a[k])
        if tag == "data":
            self.datum = [a.get("value"), a.get("data-k"), ""]
        if tag == "span" and "pbar" in a.get("class", "").split():
            self.bar = [a.get("data-k"), [], len(self.stack)]
        elif tag == "span" and self.bar is not None:
            width = re.fullmatch(r"width:([\d.]+)%", a.get("style", ""))
            self.bar[1].append((a.get("class"), width[1] if width else None))
        if tag not in VOID:
            self.stack.append(tag)
            if tag in self.SKIP:
                self.skip += 1

    def handle_endtag(self, tag):
        if tag in VOID:
            return
        while self.stack:
            top = self.stack.pop()
            if top in self.SKIP:
                self.skip -= 1
            if top == tag:
                break
        if tag == "data" and self.datum:
            self.data.append(tuple(self.datum))
            self.datum = None
        if tag == "span" and self.bar is not None and len(self.stack) == self.bar[2]:
            self.bars.append(tuple(self.bar[:2]))
            self.bar = None

    def handle_data(self, data):
        if self.datum is not None:
            self.datum[2] += data
        if not self.skip:
            self.text.append(data)


VOID = {"area", "base", "br", "col", "embed", "hr", "img", "input", "link", "meta", "source", "track", "wbr"}


def parse(path):
    page = Page()
    page.feed(path.read_text(encoding="utf-8"))
    return page


def read_tsv(path):
    with open(path, encoding="utf-8", newline="") as stream:
        rows = list(csv.DictReader(stream, delimiter="\t", quoting=csv.QUOTE_NONE))
    for r in rows:
        for k in ("assumptions", "premises", "blockers", "calls"):
            r[k] = json.loads(r[k]) if r[k] else []
    return rows


def premise_name(p):
    """As the pages name a premise: its first word when that is a dotted identifier with a capital or a dot."""
    first = (p.split() or [p])[0]
    return first if re.fullmatch(r"[A-Za-z_][\w']*(\.[\w']+)*", first) and re.search(r"[A-Z.]", first) else p


class Recount:
    """The count of each key, from the rows; `groups` maps a group to the modules its page lists. Every count but
    those of `NEVER` leaves out excluded names."""

    def __init__(self, rows, groups, documents):
        self.never = Counter(r["reason"].split(": ", 1)[0] for r in rows if r["now"] in NEVER)
        self.rows = [r for r in rows if r["now"] not in NEVER]
        self.groups, self.documents = groups, documents
        self.cache = {}
        self.parts = defaultdict(list)
        for r in self.rows:
            self.parts[("m", r["module"])].append(r)
            self.parts[("a", ".".join(r["module"].split(".")[:2]))].append(r)

    def subset(self, scope, key):
        """The rows of a module (`m`), of a group (`g`) or of an area (`a`)."""
        if scope == "g":
            return [r for m in self.groups[key] for r in self.parts[("m", m)]]
        return self.parts[(scope, key)]

    @staticmethod
    def tally(rows, what):
        if what == "names":
            return len(rows)
        if what == "modules":
            return len({r["module"] for r in rows})
        if what == "level3":
            return sum(r["level3"] == "1" for r in rows)
        kinds = COLUMNS.get(what, (what,) if what in CATEGORIES else None)
        if kinds is None:
            raise KeyError(what)
        return sum(r["now"] in kinds for r in rows)

    def __call__(self, key):
        if key not in self.cache:
            self.cache[key] = self._count(key)
        return self.cache[key]

    def _count(self, key):
        rows = self.rows
        if key == "never" or key.startswith("never:"):
            return sum(self.never.values()) if key == "never" else self.never[key[len("never:"):]]
        if "/" in key and not key.startswith(("premise:", "assumption:")):
            part, whole = key.split("/")
            a, b = self(part), self(whole)
            return f"{100 * a / b:.2f}" if b else "0.00"
        if key.startswith("src:"):
            return self.documents[key]
        if key.startswith("premise:"):
            p = key[len("premise:"):]
            return sum(r["now"] == "conditional" and p in {premise_name(q) for q in r["premises"]} for r in rows)
        if key.startswith("assumption:"):
            a, other = key[len("assumption:"):], False
            if a.endswith(":other"):
                a, other = a[:-len(":other")], True
            return sum(a in r["assumptions"] and (r["now"] != "assumed" if other else r["now"] == "assumed")
                       for r in rows)
        m = re.fullmatch(r"class:(.+):(only|listed)", key)
        if m:
            red = [r for r in rows if r["now"] == "red"]
            return sum(r["blockers"] == [m[1]] if m[2] == "only" else m[1] in r["blockers"] for r in red)
        m = re.fullmatch(r"t:([^:]+):([^:]+)", key)
        if m:
            return sum(r["dec19"] == m[1] and r["now"] == m[2] for r in rows)
        m = re.fullmatch(r"dec19:(\w+)", key)
        if m:
            return sum(r["dec19"] == m[1] for r in rows)
        m = re.fullmatch(r"nolevel3:(\w+)", key)
        if m:
            return sum(r["nolevel3"] == m[1] for r in rows)
        m = re.fullmatch(r"([mga]):(.+):(\w+)", key)
        if m:
            if m[1] == "g" and m[2] not in self.groups:
                raise KeyError(key)
            part = self.subset(m[1], m[2])
            if m[1] == "g" and m[3] == "modules":
                return len(self.groups[m[2]])
            return self.tally(part, m[3])
        red = [r for r in rows if r["now"] == "red"]
        conditional = [r for r in rows if r["now"] == "conditional"]
        if key == "given":
            green = [r for r in rows if r["now"] == "green"]
            if any(r.get("given") not in ("0", "1") for r in green):
                return "unknown"
            return sum(r["given"] == "1" for r in green)
        if key in ("given:worlds", "given:certified", "given:program"):
            relying = [r for r in rows if r["now"] == "green" and r.get("given") == "1"]
            column, value = ("worlds", "1") if key == "given:worlds" else ("callbacks", key[len("given:"):])
            if self("given") == "unknown" or any(not r.get(column) for r in relying):
                return "unknown"
            return sum(r[column] == value for r in relying)
        simple = {
            "nolevel3": lambda: sum(bool(r["nolevel3"]) for r in rows),
            "memory": lambda: sum(r["memory"] == "1" for r in rows),
            "regressions": lambda: sum(r["dec19"] == "green" and r["now"] != "green" for r in rows),
            "changed": lambda: sum(r["dec19"] != r["now"] for r in rows),
            "gained": lambda: sum(r["now"] == "green" and r["dec19"] != "green" for r in rows),
            "gained:assumed": lambda: sum(r["now"] == "assumed" and r["dec19"] != "green" for r in rows),
            "red:oneclass": lambda: sum(len(r["blockers"]) == 1 for r in red),
            "red:noclass": lambda: sum(not r["blockers"] for r in red),
            "premised": lambda: sum(bool(r["premises"]) for r in conditional),
            "unclassified": lambda: sum(not r["premises"] for r in conditional),
            "groups": lambda: len(self.groups),
            "assumptions": lambda: len({a for r in rows for a in r["assumptions"]}),
        }
        if key in simple:
            return simple[key]()
        return self.tally(rows, key)


def shown(value):
    """How a page shows a value: integers with thousands separators, percentages as they are."""
    return f"{int(value):,}" if re.fullmatch(r"\d+", str(value)) else str(value)


class Checker:
    def __init__(self, site, tsv, repo):
        self.site, self.repo = Path(site), Path(repo)
        self.manifest = json.loads((self.site / "census.json").read_text())
        self.commit = self.manifest["commit"]
        self.rows = read_tsv(tsv)
        self.problems = []
        self.pages = {p.name: parse(p) for p in sorted(self.site.glob("*.html"))}
        self.objects = {}

    def problem(self, where, text):
        self.problems.append(f"{where}: {text}")

    # Links.

    def git_objects(self, specs):
        """The type of each `<commit>:<path>` (or `<commit>^{commit}`), None when it is missing."""
        todo = [s for s in specs if s not in self.objects]
        if todo:
            out = subprocess.run(["git", "-C", str(self.repo), "cat-file", "--batch-check"], check=True,
                                 input="\n".join(todo) + "\n", capture_output=True, text=True).stdout.splitlines()
            for spec, line in zip(todo, out):
                parts = line.split()
                self.objects[spec] = parts[1] if len(parts) == 3 and parts[1] != "missing" else None
        return {s: self.objects[s] for s in specs}

    def headings(self, commit, path):
        text = subprocess.run(["git", "-C", str(self.repo), "show", f"{commit}:{path}"], check=True,
                              capture_output=True, text=True).stdout
        return {slug(m[1].strip()) for m in re.finditer(r"^#{1,6} (.*)$", text, re.M)}

    def links(self):
        if script_files(self.site.rglob("*")):
            self.problem("site", "a JavaScript file")
        repo_links = []
        for name, page in self.pages.items():
            for problem in page.problems:
                self.problem(name, problem)
            for link in page.links:
                self.link(name, link, repo_links)
        css = self.site / "assets" / "site.css"
        for url in re.findall(r"url\(\"?([^\")]+)\"?\)", css.read_text()) if css.exists() else []:
            if not (css.parent / url).exists():
                self.problem("assets/site.css", f"missing {url}")
        specs = {}
        for name, kind, commit, path, anchor in repo_links:
            specs[(name, kind, commit, path, anchor)] = (f"{commit}^{{commit}}" if kind == "commit"
                                                         else f"{commit}:{path.rstrip('/')}")
        found = self.git_objects(sorted(set(specs.values())))
        anchors = {}
        for (name, kind, commit, path, anchor), spec in specs.items():
            want = {"commit": "commit", "blob": "blob", "tree": "tree"}[kind]
            if found[spec] != want:
                self.problem(name, f"{REPO}/{kind}/{commit}/{path}: {found[spec] or 'missing'} (a {want} expected)")
            elif anchor and path.endswith(".md"):
                if (commit, path) not in anchors:
                    anchors[(commit, path)] = self.headings(commit, path)
                if anchor not in anchors[(commit, path)]:
                    self.problem(name, f"{path}#{anchor}: no such heading")

    def link(self, name, link, repo_links):
        if link.startswith(REPO + "/"):
            m = re.fullmatch(re.escape(REPO) + r"/(blob|tree|commit)/([0-9a-f]{7,40})(?:/([^#]*))?(?:#(.*))?", link)
            if not m:
                if link not in (REPO + "/",):
                    self.problem(name, f"a repository link of no known form: {link}")
                return
            repo_links.append((name, m[1], m[2], unquote(m[3] or ""), m[4]))
            return
        if re.match(r"[a-z]+:", link) or link.startswith("//"):
            return
        target, _, anchor = link.partition("#")
        file = name if not target else posixpath.normpath(target)
        path = self.site / file
        if not path.exists():
            self.problem(name, f"missing {link}")
            return
        if anchor and file.endswith(".html") and unquote(anchor) not in self.pages[file].ids:
            self.problem(name, f"{file} has no id {anchor}")

    # Numbers.

    def groups(self):
        """The modules each group page lists, and the check that every module is listed once."""
        groups = {}
        for name, page in self.pages.items():
            m = re.fullmatch(r"progress-(.+)\.html", name)
            if m:
                groups[m[1]] = sorted(i[len("module-"):] for i in page.ids if i.startswith("module-"))
        where = Counter(m for ms in groups.values() for m in ms)
        listed = {r["module"] for r in self.rows if r["now"] not in NEVER}
        for m in sorted(listed):
            if where[m] != 1:
                self.problem("group pages", f"the module {m} is on {where[m]} group pages")
        for m in sorted(set(where) - listed):
            self.problem("group pages", f"the module {m} is on a group page but has no eligible name")
        return groups

    def documents(self):
        return model.source_facts(self.repo, json.loads((HERE / "sources.json").read_text()), self.commit)

    def numbers(self):
        count = Recount(self.rows, self.groups(), self.documents())
        for name, page in self.pages.items():
            if name in ("index.html", "how.html", "progress.html"):
                keys = {key for _, key, _ in page.data}
                for key in ("green", "given", "initializers"):
                    if key not in keys:
                        self.problem(name, f"missing {key} count")
            for value, key, text in page.data:
                if key is None:
                    self.problem(name, f"a data element with no key ({text})")
                    continue
                try:
                    want = str(count(key))
                except KeyError:
                    self.problem(name, f"no count for the key {key}")
                    continue
                if value != want:
                    self.problem(name, f"{key} is {value}, the census says {want}")
                if text.strip() not in (shown(want), want + "%"):
                    self.problem(name, f"{key} shows {text!r} for {value}")
            for prefix, segments in page.bars:
                self.bar(name, count, prefix, segments)
        self.graph(count)
        self.bare()

    def bar(self, name, count, prefix, segments):
        if prefix is None:
            self.problem(name, "a bar with no key")
            return
        total = count(f"{prefix}names")
        want = [(c, f"{100 * count(prefix + c) / total:.2f}") for c in COLUMNS if count(prefix + c)]
        if segments != want:
            self.problem(name, f"the bar of {prefix or 'the census'} is {segments}, the census says {want}")

    def graph(self, count):
        """The arrows: for each group, the two groups that its red and conditional names call most."""
        page = self.site / "progress.html"
        if not page.exists():
            return
        group_of = {m: g for g, ms in count.groups.items() for m in ms}
        weight = defaultdict(Counter)
        for r in self.rows:
            g = group_of.get(r["module"])
            if r["now"] in ("red", "conditional") and g:
                for m in r["calls"]:
                    if group_of.get(m) and group_of[m] != g:
                        weight[g][group_of[m]] += 1
        arrows = {(g, h, n) for g in weight for h, n in sorted(weight[g].items(), key=lambda kv: (-kv[1], kv[0]))[:2]}
        tsv = self.site / "graph.tsv"
        lines = tsv.read_text().splitlines()[1:] if tsv.exists() else []
        listed = {tuple(l.split("\t")[:2]) + (int(l.split("\t")[2]),) for l in lines}
        if listed != arrows:
            self.problem("graph.tsv", f"{len(listed ^ arrows)} arrows differ from the census")
        html = page.read_text(encoding="utf-8")
        svg = re.search(r'<svg class="depgraph".*?</svg>', html, re.S)
        if not svg:
            if arrows:
                self.problem("progress.html", "no dependency graph")
            return
        said = set()
        for title in re.findall(r"<path [^>]*><title>([^<]*)</title>", svg[0]):
            for part in title.split("; "):
                m = re.fullmatch(r"(\S+) waits on (\S+) \(([\d,]+) calls\)", part)
                if not m:
                    self.problem("progress.html", f"an arrow title of no known form: {part}")
                    continue
                said.add((m[1], m[2], int(m[3].replace(",", ""))))
        if said != arrows:
            self.problem("progress.html", f"{len(said ^ arrows)} arrows of the graph differ from the census")
        for g, title, label in re.findall(r'<a href="progress-([^"]+)\.html"><title>([^<]*)</title>.*?'
                                   r'<text[^>]*>[^<]*</text><text[^>]*>([^<]*)</text></a>', svg[0]):
            green, names = count(f"g:{g}:green"), count(f"g:{g}:names")
            parts = [(count(f"g:{g}:{c}"), model.COLUMN_TITLES[c].lower()) for c in COLUMNS]
            said = ", ".join(f"{n:,} {category}" for n, category in parts if n)
            if title != f"{g}: {names:,} names, {said}":
                self.problem("progress.html", f"wrong category counts in graph title for {g}")
            if label != f"{100 * green / names:.0f}% green of {names:,}":
                self.problem("progress.html", f"the graph says {label} of {g}")

    def bare(self):
        """Numbers in a page's own words."""
        census = self.manifest
        lean = model.lean_version(self.repo, self.commit)
        common = set(FIXED["*"]) | {lean, lean.rsplit(".", 1)[0]}
        if census.get("date"):
            y, _, d = census["date"].split("-")
            common |= {y, str(int(d))}
        texts = {}
        for name, page in self.pages.items():
            allowed = common | FIXED.get(name, set())
            for doc in DOCUMENTS.get(name, []):
                if doc not in texts:
                    texts[doc] = set(NUMBER.findall(model.document(self.repo, self.commit, doc)))
                allowed |= texts[doc]
            for number in sorted(set(NUMBER.findall(" ".join(page.text)))):
                if number not in allowed:
                    self.problem(name, f"the number {number} comes from nowhere")

    def run(self):
        table = self.site / "census.tsv"
        if not table.exists() or hashlib.sha256(table.read_bytes()).hexdigest() != self.manifest.get("sha256"):
            self.problem("census.tsv", "the table differs from its recorded digest")
        self.links()
        self.numbers()
        return self.problems


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("site")
    parser.add_argument("--tsv", help="the census (default: the site's census.tsv)")
    parser.add_argument("--repo", default=str(HERE.parent.parent))
    args = parser.parse_args(argv)
    problems = Checker(args.site, args.tsv or Path(args.site) / "census.tsv", args.repo).run()
    print("\n".join(problems) or f"{args.site}: links and numbers check", file=sys.stderr)
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
