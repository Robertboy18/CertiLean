"""Checks a built site: its links, and every number on it.

    python3 scripts/site/check.py SITE [--tsv census.tsv] [--repo .]

Links. Every href and src of a page, and every url() of the style sheet, is a file of the site (with the id that
its anchor names), a link into the repository at a commit where the path exists (`git cat-file`; an anchor into a
Markdown file names one of its headings), or a link outside. Only the reviewed, integrity-pinned local scripts may run. No page has an `on*` attribute or a
`javascript:` link.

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
import layout  # noqa: E402
import reference  # noqa: E402
import snapshot  # noqa: E402

REPO = "https://github.com/Robertboy18/CertiLean"
COLUMNS = {"green": ("green",), "initializers": ("initializers",),
           "assumed": ("assumed",), "conditional": ("conditional",), "red": ("red",),
           "unmeasured": ("missing", "unreported")}
CATEGORIES = ("green", "initializers", "assumed", "conditional", "red", "missing", "unreported")
# Names that can never be proved count only under `never` and under `never:<class of the reason>`.
NEVER = ("never",)
# The numbers a page may state in its own words: versions, dates, the claim levels and the examples of the text.
FIXED = {
    "*": {"1", "2", "3", "2.0"},
    "index.html": {"63", "4"},
    "how.html": {"3.18"},
    "progress.html": {"64"},
    "assembly.html": {"0", "4", "7", "32", "64", "4.35", "4.36"},
    "start.html": {"3.0", "4", "7"},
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
        self.scripts, self.declarations = [], {}
        self.modules = None
        self.problems, self.stack, self.skip = [], [], 0
        self.bar = None
        self.datum = None

    def handle_starttag(self, tag, attrs):
        a = dict(attrs)
        if tag == "script":
            self.scripts.append(self.get_starttag_text() + "</script>")
        if tag == "select" and a.get("id") == "dep-mode":
            self.modules = a.get("data-modules")
        if tag == "article" and "data-kind" in a:
            self.declarations[a.get("id")] = a["data-kind"]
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
        if self.stack and self.stack[-1] == "script":
            self.problems.append("inline script content")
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

    def __init__(self, rows, groups, documents, inventory=None, *, targets=frozenset()):
        self.modules = inventory["modules"] if inventory else {r["module"] for r in rows}
        self.never = Counter(r["reason"].split(": ", 1)[0] for r in rows if r["now"] in NEVER)
        self.rows = [r for r in rows if r["now"] not in NEVER]
        bodies = ((r["module"], r["name"]) for r in self.rows if not r.get("externSymbol"))
        self.assembly = model.assembly_rows(bodies, targets, complete=bool(inventory and targets))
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

    def tally(self, rows, what):
        if what == "names":
            return len(rows)
        if what == "modules":
            return len({r["module"] for r in rows})
        if what == "certificates":
            return sum(r["now"] in {"green", "conditional", "assumed", "initializers"} for r in rows)
        if what == "refines":
            return sum(r["proof"] == "refines" or bool(r.get("bodyRefinement")) for r in rows)
        if what == "bodies":
            return sum(not r.get("externSymbol") for r in rows)
        if what == "optimized":
            return sum(not r.get("externSymbol") and
                       (r["proof"] == "refines" or bool(r.get("bodyRefinement"))) for r in rows)
        if what == "sourceBodies":
            return sum(not r.get("externSymbol") and r["source"] == "1" for r in rows)
        if what == "assembly":
            return sum((r["module"], r["name"]) in self.assembly for r in rows)
        if what == "imports":
            return sum(not r.get("externSymbol") and r.get("fragment") == "imports" for r in rows)
        if what == "externals":
            return sum(bool(r.get("externSymbol")) for r in rows)
        if what == "implemented":
            return sum(bool(r.get("externSymbol") and r["proof"]) for r in rows)
        if what == "source":
            return sum(r["source"] == "1" for r in rows)
        if what == "green_source":
            return sum(r["now"] == "green" and r["source"] == "1" for r in rows)
        kinds = COLUMNS.get(what, (what,) if what in CATEGORIES else None)
        if kinds is None:
            raise KeyError(what)
        return sum(r["now"] in kinds for r in rows)

    def __call__(self, key):
        if key not in self.cache:
            self.cache[key] = self._count(key)
        return self.cache[key]

    __getitem__ = __call__

    def _count(self, key):
        rows = self.rows
        if key == "unprovedexterns" or key.startswith("boundary:"):
            return sum(bool(r.get("externSymbol")) and not r["proof"] and
                       (key == "unprovedexterns" or r.get("boundary") == key.split(":")[1]) for r in rows)
        if "/" in key and not key.startswith(("premise:", "assumption:")):
            part, whole = key.split("/")
            a, b = self(part), self(whole)
            if part.startswith("lib:"):
                return model.level_percentage(a, b)
            return f"{100 * a / b:.2f}" if b else "0.00"
        if key.startswith("lib:"):
            _, root, metric = key.split(":")
            def selected(module):
                return root == "All" or model.library(module) == root
            if metric == "modules":
                return sum(selected(m) for m in self.modules)
            return self.tally([r for r in rows if selected(r["module"])], metric)
        if key == "never" or key.startswith("never:"):
            return sum(self.never.values()) if key == "never" else self.never[key[len("never:"):]]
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
        m = re.fullmatch(r"equation:(\w+)", key)
        if m:
            return sum(r["equation"] == m[1] for r in rows)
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
            "equation": lambda: sum(bool(r["equation"]) for r in rows),
            "memory": lambda: sum(r["memory"] == "1" and r["now"] == "green" for r in rows),
            "both": lambda: sum(r["now"] == "green" and r["memory"] == r.get("given") == "1" for r in rows),
            "neither": lambda: sum(r["now"] == "green" and not r["memory"] and r.get("given") == "0" for r in rows),
            "direct": lambda: sum(bool(r["source"]) and r["proof"] != "refines"
                                  and not r.get("bodyRefinement") for r in rows),
            "companions": lambda: sum(bool(r.get("bodyRefinement")) for r in rows),
            "every": lambda: sum(bool(r["source"]) and r.get("runtime") == "every runtime interface" for r in rows),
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
        self.occurrences = Counter(r["name"] for r in self.rows)
        self.problems = []
        self.pages = {p.relative_to(self.site).as_posix(): parse(p) for p in sorted(self.site.rglob("*.html"))}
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
        interactive = "search" in self.manifest
        approved = {"graph.js", "search.js", "moved.js"} if interactive else set()
        for p in script_files(self.site.rglob("*")):
            if (p.parent != self.site / "assets" or p.name not in approved or p.is_symlink()
                    or p.read_bytes() != (HERE / "assets" / p.name).read_bytes()):
                self.problem(p, "unexpected or modified JavaScript file")
        repo_links = []
        for name, page in self.pages.items():
            expected = [layout.script_tag(n).replace('src="assets/', 'src="' + '../' * name.count('/') + 'assets/')
                        for n in layout.scripts(name)] if interactive else []
            if page.scripts != expected:
                self.problem(name, "unexpected script element or script integrity value")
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
        file = name if not target else posixpath.normpath(posixpath.join(posixpath.dirname(name), target))
        if file.startswith(("../", "/")) or file == "..":
            self.problem(name, f"link outside the site: {link}")
            return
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
            m = re.fullmatch(r"coverage/(.+)\.html", name)
            if m:
                groups[m[1].replace("/", ".")] = sorted(i[len("module-"):] for i in page.ids if i.startswith("module-"))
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
        path = self.site / "inventory.json"
        inventory = None
        if path.is_file():
            inventory = json.loads(path.read_bytes())
            counts = Counter(r["module"] for r in self.rows)
            if (inventory["commit"] != self.manifest["census"] or inventory["lean"] != self.manifest["lean"]
                    or inventory["sha256"] != self.manifest["sha256"] or counts.keys() - inventory["modules"].keys()):
                self.problem(path.name, "coverage and inventory disagree")
            for module, info in inventory["modules"].items():
                if counts[module] != info["names"]:
                    self.problem(path.name, f"wrong count for {module}")
        count = Recount(self.rows, self.groups(), self.documents(), inventory,
                        targets=model.witness_targets(self.repo, self.commit))
        for name, page in self.pages.items():
            if name == "progress.html":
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
                labels = (shown(want), want + "%")
                if key == "green" and count("green") == count("names") > 0:
                    labels = ("All",)
                if "/" in key and not key.startswith(("premise:", "assumption:")):
                    part, whole = key.split("/")
                    # A percentage can round up even when a function is missing.
                    if key.startswith("lib:"):
                        labels = (want + "%",)
                    elif count(part) == count(whole) > 0:
                        labels = ("All",)
                if text.strip() not in labels:
                    self.problem(name, f"{key} shows {text!r} for {value}")
            for prefix, segments in page.bars:
                self.bar(name, count, prefix, segments)
        self.graph(count)
        self.figures(count)
        self.source_proofs()
        self.bare()

    def source_proofs(self):
        """A source index entry must lead to the corresponding row with a source proof."""
        page = "source.html"
        if page not in self.pages:
            self.problem(page, "missing source index")
            return
        expected = Counter((r["module"] + "/" if self.occurrences[r["name"]] > 1 else "") + r["name"]
                           for r in self.rows if r["source"] == "1")
        found = Counter(unquote(link.partition("#")[2]) for link in self.pages[page].links
                        if link.startswith("coverage/") and "#" in link)
        if found != expected:
            self.problem(page, "source index differs from the census")

    def figures(self, count):
        """Check the full plot, including its labels, bar widths and accessible description."""
        areas = {key for kind, key in count.parts if kind == "a"}
        snapshots = snapshot.outputs(count, areas, self.manifest["census"], self.manifest["lean"])
        for name, expected in snapshots.items():
            path = self.site / name
            if not path.is_file() or path.read_text(encoding="utf-8") != expected:
                self.problem(name, "published coverage differs from the module reports")
        charts = {"coverage": snapshots["assets/coverage.svg"]}
        for name in ("goals", "replacement", "timing", "paired"):
            charts[name] = model.document(self.repo, self.commit, f"audit/decide/native/{name}.svg")
        for name, svg in charts.items():
            page = "progress.html" if name == "coverage" else "index.html"
            if (self.site / page).read_text(encoding="utf-8").count(svg.strip()) != 1:
                self.problem(page, f"missing or changed {name} figure")

    def bar(self, name, count, prefix, segments):
        if prefix is None:
            self.problem(name, "a bar with no key")
            return
        total = count(f"{prefix}names")
        want = [(c, f"{100 * count(prefix + c) / total:.2f}") for c in COLUMNS if count(prefix + c)]
        if segments != want:
            self.problem(name, f"the bar of {prefix or 'the census'} is {segments}, the census says {want}")

    def graph(self, count):
        """Recount all directed group pairs, including every call past the second destination."""
        from html import escape
        from xml.etree import ElementTree

        if not (self.site / "progress.html").exists():
            return
        group_of = {m: g for g, ms in count.groups.items() for m in ms}
        pairs, unresolved = Counter(), Counter()
        calls = Counter()
        for row in self.rows:
            if row["now"] in NEVER:
                continue
            source = group_of.get(row["module"])
            for module in set(row["calls"]):
                target = group_of.get(module)
                if source and target and module != row["module"]:
                    calls[row["module"], module, row["now"] in ("red", "conditional")] += 1
                if source and target and source != target:
                    pairs[source, target] += 1
                    if row["now"] in ("red", "conditional"):
                        unresolved[source, target] += 1
        if group_of and "search" in self.manifest and "graph.html" in self.pages:
            try:
                data = json.loads(self.pages["graph.html"].modules or "[]")
                names = [module for module, _, _ in data]
                if [(m, g) for m, g, _ in data] != sorted(group_of.items()):
                    self.problem("graph.html", "module list differs from the census")
                seen = Counter()
                for m, g, targets in data:
                    report = self.pages[layout.report_page(g)]
                    if "module-" + m not in report.ids:
                        self.problem("graph.html", f"missing module anchor for {m}")
                    for j, n, k in targets:
                        if not (0 <= j < len(names) and n > 0 and 0 <= k <= n):
                            raise ValueError("invalid destination or count")
                        seen[m, names[j], False] += n - k
                        seen[m, names[j], True] += k
                if +seen != calls:
                    self.problem("graph.html", "module call counts differ from the census")
            except (IndexError, KeyError, TypeError, ValueError) as err:
                self.problem("graph.html", f"invalid module graph ({err})")

        ordered = sorted(pairs.items(), key=lambda item: (item[0][0], -item[1], item[0][1]))
        connected = {group for pair in pairs for group in pair}
        expected = ["group\twaits on\tcalls"] + [f"{g}\t{h}\t{n}" for (g, h), n in ordered]
        tsv = self.site / "graph.tsv"
        if not tsv.exists() or tsv.read_text(encoding="utf-8").splitlines() != expected:
            self.problem("graph.tsv", "the directed call counts differ from the census")

        def link(g):
            return f'<a href="{layout.report_page(g)}">{escape(g)}</a>'

        lines = []
        for g in sorted(count.groups):
            lines.append(f"<strong>{link(g)}</strong>")
            calls = [f"  → {link(h)} ({n:,} total, {unresolved[g, h]:,} from red or conditional)"
                     for (source, h), n in ordered if source == g]
            lines.extend(calls or ["  No outgoing calls listed"])

        for page in ("progress.html", "graph.html"):
            if not (self.site / page).exists():
                self.problem(page, "missing dependency graph page")
                continue
            html = (self.site / page).read_text(encoding="utf-8")
            listing = re.search(r'<pre [^>]*aria-label="Calls by group">(.*?)</pre>', html, re.S)
            if not listing or listing[1].splitlines() != lines:
                self.problem(page, "the text list of calls differs from the census")
            svg = re.search(r'<svg class="depgraph".*?</svg>', html, re.S)
            if not svg:
                if count.groups:
                    self.problem(page, "missing dependency graph")
                continue
            try:
                root = ElementTree.fromstring(svg[0])
            except ElementTree.ParseError as e:
                self.problem(page, f"malformed dependency graph: {e}")
                continue
            ns = "{http://www.w3.org/2000/svg}"
            markers = {m.get("id") for m in root.findall(f"{ns}defs/{ns}marker") if m.find(ns + "path") is not None}
            if markers != {"dep-arrow", "dep-arrow-from", "dep-arrow-to"}:
                self.problem(page, "missing graph arrowheads")
            if root.findtext(ns + "title") != f"{len(count.groups):,} module groups and {len(pairs):,} connections":
                self.problem(page, "wrong graph size")
            nodes = root.findall(ns + "a")
            if Counter(a.get("data-group") for a in nodes) != Counter(count.groups.keys()):
                self.problem(page, "graph groups differ from the census")
            boxes = {}
            for a in nodes:
                g = a.get("data-group")
                if g not in count.groups:
                    continue
                green, total = count(f"g:{g}:green"), count(f"g:{g}:names")
                parts = [(c, count(f"g:{g}:{c}")) for c in COLUMNS]
                said = ", ".join(f"{n:,} {model.COLUMN_TITLES[c].lower()}" for c, n in parts if n)
                if a.findtext(ns + "title") != f"{g}: {total:,} names, {said}":
                    self.problem(page, f"wrong category counts in graph title for {g}")
                labels = [text.text for text in a.findall(ns + "text")]
                if labels != [g, f"{green:,} / {total:,} green"] or a.get("href") != layout.report_page(g):
                    self.problem(page, f"wrong graph label or link for {g}")
                try:
                    box, *bars = a.findall(ns + "rect")
                    x, y, w, h = (float(box.attrib[k]) for k in ("x", "y", "width", "height"))
                    if box.get("stroke-dasharray") != (None if g in connected else "5 3"):
                        self.problem(page, f"wrong graph connection status for {g}")
                    boxes[g] = (x, y, w, h)
                    widths = [(b.get("data-category"), float(b.attrib["width"])) for b in bars]
                    wanted = [(c, (w - 2) * n / total) for c, n in parts if n]
                    if len(widths) != len(wanted) or any(c != d or abs(actual - expected) > 0.11
                                                         for (c, actual), (d, expected) in zip(widths, wanted)):
                        self.problem(page, f"wrong graph bar for {g}")
                except (KeyError, ValueError, ZeroDivisionError):
                    self.problem(page, f"invalid graph box for {g}")

            def on_border(g, px, py):
                if g not in boxes:
                    return False
                x, y, w, h = boxes[g]
                return x <= px <= x + w and min(abs(py - y), abs(py - y - h)) < 0.2

            paths = root.findall(f"{ns}g/{ns}path")
            if Counter((p.get("data-from"), p.get("data-to")) for p in paths) != Counter(pairs.keys()):
                self.problem(page, "graph arrows differ from the census")
            for path in paths:
                g, h = path.get("data-from"), path.get("data-to")
                n = pairs[g, h]
                k = unresolved[g, h]
                title = f"{g} → {h} ({n:,} total, {k:,} from red or conditional functions)"
                if (path.findtext(ns + "title") != title or path.get("data-calls") != str(n)
                        or path.get("data-open") != str(k)):
                    self.problem(page, f"wrong graph call count for {g} to {h}")
                path_data = path.get("d", "")
                coords = list(map(float, re.findall(r"-?\d+(?:\.\d+)?", path_data)))
                if (path.get("marker-end") != "url(#dep-arrow)" or len(coords) < 8
                        or not on_border(g, *coords[:2]) or not on_border(h, *coords[-2:])):
                    self.problem(page, f"wrong graph endpoints for {g} to {h}")

    def bare(self):
        """Numbers in a page's own words."""
        census = self.manifest
        lean = model.lean_version(self.repo, self.commit)
        common = set(FIXED["*"]) | {lean, lean.rsplit(".", 1)[0]}
        texts = {}
        for name, page in self.pages.items():
            # The whole generated reference, including numeric literals in Lean docstrings,
            # is checked against the export manifest by indexes().
            if "reference" in self.manifest and (name == "api.html" or name.startswith("api/")):
                continue
            allowed = common | FIXED.get(name, set())
            for doc in DOCUMENTS.get(name, []):
                if doc not in texts:
                    texts[doc] = set(NUMBER.findall(model.document(self.repo, self.commit, doc)))
                allowed |= texts[doc]
            for number in sorted(set(NUMBER.findall(" ".join(page.text)))):
                if number not in allowed:
                    self.problem(name, f"the number {number} comes from nowhere")

    def indexes(self):
        """Check the rendered reference and every search result against its destination."""
        for key, filename in (("reference", "reference.json"), ("search", "search.json")):
            path = self.site / filename
            if key not in self.manifest:
                if path.exists():
                    self.problem(filename, "unexpected index")
                continue
            if not path.is_file() or hashlib.sha256(path.read_bytes()).hexdigest() != self.manifest[key]:
                self.problem(filename, "index differs from its recorded digest")
                continue
            data = json.loads(path.read_text())
            modules = {name[4:-5].replace("/", ".") for name in self.pages if name.startswith("api/")}
            if key == "reference":
                expected = {"api.html"} | {reference.module_page(m) for m in modules}
                if set(data) != expected:
                    self.problem(filename, "reference page list differs from the API index")
                for name in expected & data.keys():
                    if name not in self.pages or hashlib.sha256((self.site / name).read_bytes()).hexdigest() != data[name]:
                        self.problem(name, "reference differs from Lean export")
                continue
            if data["modules"] != sorted(modules):
                self.problem(filename, "module list differs from the reference")
                continue
            expected = Counter((m, name, kind) for m in modules
                               for name, kind in self.pages[reference.module_page(m)].declarations.items())
            indexed = Counter((data["modules"][i], reference.anchor(name), kind)
                              for name, kind, i in data["declarations"] if 0 <= i < len(data["modules"]))
            if indexed != expected or len(data["declarations"]) != sum(indexed.values()):
                self.problem(filename, "declarations differ from the reference")
            names = Counter((r["name"], model.SHORT.get(r["now"], r["now"]), r["module"]) for r in self.rows)
            if Counter((n, verdict, m) for n, verdict, m, _ in data["coverage"]) != names:
                self.problem(filename, "coverage results differ from the census")
            for name, _, module, href in data["coverage"]:
                page, sep, fragment = href.partition("#")
                target = f"{module}/{name}" if self.occurrences[name] > 1 else name
                if (not sep or fragment != target or page not in self.pages or target not in self.pages[page].ids
                        or not (page.startswith("coverage/") or page == "never.html")):
                    self.problem(filename, f"bad coverage link for {module} / {name}")
            for title, href, _ in data["guides"]:
                page, sep, fragment = href.partition("#")
                if page not in self.pages or (sep and unquote(fragment) not in self.pages[page].ids):
                    self.problem(filename, f"bad guide link for {title}")

    def run(self):
        table = self.site / "census.tsv"
        if not table.exists() or hashlib.sha256(table.read_bytes()).hexdigest() != self.manifest.get("sha256"):
            self.problem("census.tsv", "the table differs from its recorded digest")
        self.links()
        self.indexes()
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
