"""Tests of the site generator: a synthetic census with assumptions, built and checked by check.py, check.py on
sites with a wrong number, a broken link or a script, and the figures and the graph drawn without overlaps.

    python3 scripts/site/test_site.py

With `SITE_TSV` (census-match.py --tsv output) and `SITE_CENSUS` (its commit) set, the site of that census is
built and checked too.
"""

import json
import os
import re
import shutil
import sys
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import build  # noqa: E402
import check  # noqa: E402
import figures  # noqa: E402
import graph  # noqa: E402
from markdown import Renderer  # noqa: E402
from model import FIELDS, WORLDS, Census, read_rows  # noqa: E402

REPO = HERE.parent.parent
VALIDATOR = "callee: the body validator leaves 1 hole in the body"
NOCODE = "no code of its own: Lean marks it noncomputable and compiles no code for it."
GONE = "not in Lean 4.37: Lean 4.37 has no declaration with this name."


def row(module, name, dec19, now, level3="", nolevel3="", memory="", assumptions=(), premises=(), blockers=(),
        calls=(), reason=""):
    lists = [json.dumps(list(x)) if x else "" for x in (assumptions, premises, blockers, calls)]
    return [module, name, dec19, now, level3, nolevel3, memory, *lists, reason]


# Every category, assumptions (one stated by a conditional name too), the regressions (to
# conditional and to green under assumptions), the two classes of names that can never be proved, and calls between groups in
# both directions.
ROWS = [
    row("Init.Data.Array.Basic", "Array.allDiff", "red", "red", blockers=["closedRead"], calls=["Init.Core"],
        reason=VALIDATOR),
    row("Init.Data.Array.Basic", "Array.map", "green", "green", level3="1"),
    row("Init.Data.Array.Basic", "Array.foldl", "red", "assumed", assumptions=["ExternSpec lean_array_fget",
                                                                               "NoOverflow"]),
    row("Init.Data.Array.Basic", "Array.push", "green", "assumed", assumptions=["NoOverflow"]),
    row("Init.Data.Array.Basic", "Array.back", "conditional", "assumed", assumptions=["NoOverflow"]),
    row("Init.Data.Array.Lemmas", "Array.size_push", "noSource", "never", reason=NOCODE),
    row("Init.Core", "Nat.add", "green", "conditional", assumptions=["NoOverflow"],
        premises=["OnceStatics.Warm caller", "1 + n < 2 ^ 31"], calls=["Std.Data.HashMap.Basic"]),
    row("Init.Core", "Function.comp", "red", "conditional", calls=["Std.Data.HashMap.Basic"]),
    row("Init.Core", "id", "red", "green", nolevel3="opaque", memory="1"),
    row("Init.Core", "Prod.map", "red", "red", blockers=["rc", "jp"], calls=["Init.Data.Array.Basic"]),
    row("Init.Core", "Task.bind", "red", "red", reason="extern: implemented by the C function lean_task_bind"),
    row("Init.Core", "_private.Init.Core.0.secret", "green", "green", level3="1"),
    row("Init.Core", "«term_∘_»", "noSource", "never", reason=NOCODE),
    row("Init.Core", "Nat.oldName", "red", "never", reason=GONE),
    row("Std.Data.HashMap.Basic", "Std.HashMap.insert", "missing", "missing"),
    row("Std.Data.HashMap.Basic", "Std.HashMap.erase", "unreported", "unreported"),
    row("Std.Data.HashMap.Basic", "Std.HashMap.empty", "green", "green", level3="1", memory="1"),
    row("Std.Old.Gone", "Std.Old.thing", "green", "never", reason=GONE),
    row("Std.Old.Gone", "Std.Old.other", "noSource", "never", reason=GONE),
    row("Init.Data.Float", "Float.old", "red", "never", reason=GONE),
]


def write_tsv(path, rows):
    path.write_text("\t".join(FIELDS) + "\n" + "".join("\t".join(r) + "\n" for r in rows), encoding="utf-8")


class Build(build.Build):
    """The generator, with empty stand-ins for the fonts and their licenses when no branch has them."""

    def copy_fonts(self, to):
        try:
            super().copy_fonts(to)
        except ValueError:
            to.mkdir(parents=True, exist_ok=True)
            named = re.findall(r'url\("fonts/([^"]+)"\)', (HERE / "assets/site.css").read_text())
            for page in (HERE / "pages").glob("*.html"):
                named += re.findall(r'href="assets/fonts/([^"]+)"', page.read_text(encoding="utf-8"))
            for name in named:
                (to / name).write_bytes(b"")


def build_site(tsv, census, out):
    return Build(REPO, tsv, census).build(out)


def sample(d):
    """Points along an SVG path of M, L and C commands."""
    points, at = [], None
    for cmd, args in re.findall(r"([MLC])([^MLC]*)", d):
        v = list(map(float, args.split()))
        if cmd == "M":
            at = (v[0], v[1])
            points.append(at)
        elif cmd == "L":
            points += [(at[0] + (v[0] - at[0]) * t / 20, at[1] + (v[1] - at[1]) * t / 20) for t in range(1, 21)]
            at = (v[0], v[1])
        else:
            c1, c2, end = (v[0], v[1]), (v[2], v[3]), (v[4], v[5])
            for t in (i / 60 for i in range(1, 61)):
                points.append(tuple((1 - t) ** 3 * at[k] + 3 * t * (1 - t) ** 2 * c1[k] + 3 * t * t * (1 - t) * c2[k]
                                    + t ** 3 * end[k] for k in (0, 1)))
            at = end
    return points


def lines_over_boxes(svg):
    """The lines of the graph that pass through a group's box."""
    boxes = [tuple(map(float, m)) for m in
             re.findall(rf'<rect x="([\d.]+)" y="([\d.]+)" width="([\d.]+)" height="{graph.NODE_H}"', svg)]
    return [d for d in re.findall(r'<path d="(M[^"]+)" fill="none"', svg)
            if any(x + 1 < px < x + w - 1 and y + 1 < py < y + graph.NODE_H - 1
                   for x, y, w in boxes for px, py in sample(d))]


class Synthetic(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = Path(tempfile.mkdtemp(prefix="site-test-"))
        cls.tsv = cls.tmp / "census.tsv"
        write_tsv(cls.tsv, ROWS)
        cls.site = build_site(cls.tsv, "HEAD", cls.tmp / "site")
        cls.pages = {p.name: p.read_text(encoding="utf-8") for p in cls.site.glob("*.html")}

    @classmethod
    def tearDownClass(cls):
        shutil.rmtree(cls.tmp)

    def fact(self, page, key):
        values = re.findall(rf'<data value="([^"]*)" data-k="{re.escape(key)}">', self.pages[page])
        self.assertTrue(values, f"{page} shows no {key}")
        return values[0]

    def test_check(self):
        self.assertEqual(check.Checker(self.site, self.tsv, REPO).run(), [])

    def test_proof_scope_labels(self):
        for name, html in self.pages.items():
            self.assertNotRegex(html, r"(?i)\blevel[ -]\(?[123]\b", name)
        for page in ("index.html", "how.html"):
            for scope in ("Compiler IR → C", "Lean source → C", "Lean source → assembly"):
                self.assertIn(scope, self.pages[page])
        self.assertIn("Lean source → C", self.pages["progress-Init.Data.Array.html"])

    def test_green_and_assumed_apart(self):
        for page in ("index.html", "how.html", "progress.html"):
            self.assertEqual(self.fact(page, "green"), "4")
            self.assertEqual(self.fact(page, "assumed"), "3")
        self.assertEqual(self.fact("progress.html", "green/names"), f"{100 * 4 / 14:.2f}", "of the names that can be proved")

    def test_given_and_initializers(self):
        self.assertEqual(self.fact("index.html", "given"), "unknown")
        rows = ROWS + [row("Init.Core", "Once.value", "red", "initializers")]
        tsv = self.tmp / "extended.tsv"
        flags = ["1" if r[1] in ("Array.map", "Once.value") else "0" for r in rows]

        def write():
            lines = ["\t".join(FIELDS + ("given",))]
            lines.extend("\t".join(r + [f]) for r, f in zip(rows, flags))
            tsv.write_text("\n".join(lines) + "\n", encoding="utf-8")

        write()
        site = build_site(tsv, "HEAD", self.tmp / "extended")
        self.assertEqual(check.Checker(site, tsv, REPO).run(), [])
        for name in ("index.html", "how.html", "progress.html"):
            html = (site / name).read_text()
            for key, count in (("green", 4), ("given", 1), ("initializers", 1)):
                self.assertIn(f'<data value="{count}" data-k="{key}">', html)
        self.assertIn("1 initializers", (site / "progress.html").read_text())
        self.assertIn("Once.value", (site / "progress-Init.Core.html").read_text())
        flags[1] = ""
        write()
        self.assertEqual(Census(read_rows(tsv)).facts["given"], "unknown")
        self.assertTrue(any("given" in p for p in check.Checker(site, tsv, REPO).run()))
        flags[1] = "0"
        write()
        self.assertEqual(Census(read_rows(tsv)).facts["given"], 0)
        flags[1] = "?"
        write()
        with self.assertRaisesRegex(ValueError, "given"):
            read_rows(tsv)

    def test_claims_over_worlds(self):
        self.assertEqual(Census(read_rows(self.tsv)).facts["given:worlds"], "unknown")
        self.assertNotIn("given:worlds", (self.site / "index.html").read_text())
        rows = ROWS + [row("Init.Core", "Array.any", "red", "green")]
        tsv = self.tmp / "worlds.tsv"
        given = ["1" if r[1] in ("Array.map", "Array.any") else "0" for r in rows]
        worlds = ["1" if r[1] == "Array.map" else "0" for r in rows]

        def write():
            lines = ["\t".join(FIELDS + ("given",) + WORLDS)]
            lines.extend("\t".join(r + [g, w, w.replace("0", ""), "", '["g"]' if w == "1" else ""])
                         for r, g, w in zip(rows, given, worlds))
            tsv.write_text("\n".join(lines) + "\n", encoding="utf-8")

        write()
        site = build_site(tsv, "HEAD", self.tmp / "worlds")
        self.assertEqual(check.Checker(site, tsv, REPO).run(), [])
        html = (site / "index.html").read_text()
        self.assertIn('<data value="2" data-k="given">', html)
        self.assertIn('<data value="1" data-k="given:worlds">', html)
        worlds[given.index("1")] = ""
        write()
        self.assertEqual(Census(read_rows(tsv)).facts["given:worlds"], "unknown")
        self.assertTrue(any("given:worlds" in p for p in check.Checker(site, tsv, REPO).run()))
        worlds[given.index("1")] = "?"
        write()
        with self.assertRaisesRegex(ValueError, "worlds"):
            read_rows(tsv)

    def test_kinds_of_callbacks(self):
        rows = ROWS + [row("Init.Core", f"Array.{name}", "red", "green") for name in ("any", "all", "find", "count")]
        kinds = {"Array.map": "certified", "Array.any": "program", "Array.all": "needs", "Array.find": "certified",
                 "Array.count": "domain", "id": "program"}
        tsv = self.tmp / "callbacks.tsv"

        def write(worlds="1"):
            lines = ["\t".join(FIELDS + ("given",) + WORLDS + ("callbacks",))]
            lines.extend("\t".join(r + ["1" if r[1] in kinds and r[1] != "id" else "0", worlds, "1", "", "", kinds.get(r[1], "")])
                         for r in rows)
            tsv.write_text("\n".join(lines) + "\n", encoding="utf-8")

        write()
        site = build_site(tsv, "HEAD", self.tmp / "callbacks")
        self.assertEqual(check.Checker(site, tsv, REPO).run(), [])
        html = (site / "index.html").read_text()
        for key, count in (("given", 5), ("given:worlds", 5), ("given:certified", 2), ("given:program", 1)):
            self.assertIn(f'<data value="{count}" data-k="{key}">', html)
        core = (site / "progress-Init.Core.html").read_text()
        for text in build.SECOND_CLAIM.values():
            self.assertIn(text, core + (site / "progress-Init.Data.Array.html").read_text())
        kinds["Array.all"] = ""
        write()
        self.assertEqual(Census(read_rows(tsv)).facts["given:certified"], "unknown")
        self.assertTrue(any("given:certified" in p for p in check.Checker(site, tsv, REPO).run()))
        self.assertNotIn("given:certified", (build_site(tsv, "HEAD", self.tmp / "unknown") / "index.html").read_text())
        write(worlds="0")
        with self.assertRaisesRegex(ValueError, "callbacks"):
            read_rows(tsv)
        kinds["Array.all"] = "?"
        write()
        with self.assertRaisesRegex(ValueError, "callbacks"):
            read_rows(tsv)

    def test_assumptions(self):
        self.assertEqual(self.fact("progress.html", "assumption:NoOverflow"), "3")
        self.assertEqual(self.fact("progress.html", "assumption:NoOverflow:other"), "1")
        self.assertEqual(self.fact("progress.html", "assumption:ExternSpec lean_array_fget"), "1")
        self.assertEqual(self.fact("progress.html", "assumption:ExternSpec lean_array_fget:other"), "0")
        self.assertIn("assumes <code>NoOverflow</code>", self.pages["progress-Init.Data.Array.html"])

    def test_columns(self):
        self.assertEqual(self.fact("progress.html", "conditional"), "2")
        self.assertEqual(self.fact("progress.html", "red"), "3")
        self.assertEqual(self.fact("progress.html", "never"), "6")
        self.assertEqual(self.fact("progress.html", "names"), "14")
        self.assertEqual(self.fact("progress.html", "unmeasured"), "2")
        self.assertEqual(self.fact("progress.html", "level3"), "3")
        self.assertEqual(self.fact("progress.html", "nolevel3"), "1")
        self.assertEqual(self.fact("progress.html", "memory"), "2")
        self.assertEqual(self.fact("progress-Init.Core.html", "g:Init.Core:names"), "6")

    def test_regressions(self):
        page = self.pages["progress.html"]
        self.assertEqual(self.fact("progress.html", "regressions"), "2")
        self.assertEqual(self.fact("progress.html", "gained"), "1")
        self.assertEqual(self.fact("progress.html", "gained:assumed"), "2")
        regressions = page[page.index('id="changes"'):page.index('id="areas"')]
        for name in ("Array.push", "Nat.add", "Std.Old.thing", "_private.Init.Core.0.secret"):
            self.assertEqual(name in regressions, name in ("Array.push", "Nat.add"), name)
        self.assertIn("Prod.map", self.pages["progress-Init.Core.html"])

    def test_never(self):
        page = self.pages["never.html"]
        for reason, count in ((NOCODE, 2), (GONE, 4)):
            why, text = reason.split(": ", 1)
            self.assertEqual(self.fact("never.html", f"never:{why}"), str(count))
            self.assertEqual(page.count(text), count)
        tsv = self.tmp / "not-done-yet.tsv"
        write_tsv(tsv, ROWS + [row("Init.Core", "hard", "red", "never", reason="too hard: nobody has done it yet")])
        with self.assertRaisesRegex(ValueError, "class of reasons"):
            read_rows(tsv)
        for name in ("Array.size_push", "«term_∘_»", "Nat.oldName", "Std.Old.thing", "Std.Old.other", "Float.old", "id"):
            self.assertIn(f"<code>{build.esc(name)}</code>", page)
        for name in ("Std.HashMap.insert", "Std.HashMap.erase", "Task.bind"):
            self.assertNotIn(name, page, "not measured and red can still be proved")
        self.assertNotIn("Float.old", self.pages["progress.html"])
        for name, html in self.pages.items():
            if name.startswith("progress-"):
                self.assertNotRegex(html, "Nat.oldName|Array.size_push|Float.old", name)
        self.assertNotIn("progress-Std.Old.html", self.pages)
        self.assertIn('href="never.html#Std.Old.thing"', self.pages["names-O.html"])

    def test_pages(self):
        expected = {"index.html", "how.html", "assembly.html", "compare.html", "progress.html", "roadmap.html",
                    "start.html", "never.html", "changes.html", "progress-Init.Core.html",
                    "progress-Init.Data.Array.html", "progress-Std.Data.HashMap.html"}
        self.assertLessEqual(expected, set(self.pages))
        self.assertEqual({p for p in self.pages if p.startswith("names-")},
                         {"names-A.html", "names-F.html", "names-H.html", "names-I.html", "names-N.html",
                          "names-O.html", "names-P.html", "names-S.html", "names-T.html"})
        self.assertFalse(list(self.site.rglob("*.js")))
        for name, html in self.pages.items():
            self.assertNotIn("<script", html.lower(), name)
            self.assertNotRegex(html, r"\bon[a-z]+=", name)
        self.assertEqual((self.site / "graph.tsv").read_text().split("\n")[0], "group\twaits on\tcalls")
        self.assertEqual((self.site / "census.tsv").read_bytes(), self.tsv.read_bytes())

    def test_graph(self):
        census = Census(read_rows(self.tsv))
        svg, tsv, arrows, rest = graph.svg(census)
        self.assertEqual(sorted(arrows), [("Init.Core", "Init.Data.Array", 1), ("Init.Core", "Std.Data.HashMap", 2),
                                          ("Init.Data.Array", "Init.Core", 1)])
        self.assertEqual(rest, [])
        self.assertEqual(lines_over_boxes(svg), [])
        self.assertNotIn("<text", re.sub(r"<a href=.*?</a>", "", svg), "every text of the graph is a group's")


class Broken(unittest.TestCase):
    """check.py finds what is wrong with a site."""

    @classmethod
    def setUpClass(cls):
        cls.tmp = Path(tempfile.mkdtemp(prefix="site-test-"))
        cls.tsv = cls.tmp / "census.tsv"
        write_tsv(cls.tsv, ROWS)
        cls.good = build_site(cls.tsv, "HEAD", cls.tmp / "good")

    @classmethod
    def tearDownClass(cls):
        shutil.rmtree(cls.tmp)

    def problems(self, page, old, new):
        site = self.tmp / "bad"
        if site.exists():
            shutil.rmtree(site)
        shutil.copytree(self.good, site)
        text = (site / page).read_text(encoding="utf-8")
        self.assertIn(old, text)
        (site / page).write_text(text.replace(old, new, 1), encoding="utf-8")
        return check.Checker(site, self.tsv, REPO).run()

    def assertFinds(self, page, old, new, said):
        problems = self.problems(page, old, new)
        self.assertTrue(any(said in p for p in problems), problems)

    def test_number(self):
        self.assertFinds("progress.html", '<data value="4" data-k="green">4</data>',
                         '<data value="5" data-k="green">5</data>', "green")

    def test_shown_number(self):
        self.assertFinds("progress.html", '<data value="4" data-k="green">4</data>',
                         '<data value="4" data-k="green">5</data>', "green")

    def test_bar(self):
        self.assertFinds("progress.html", 'class="green" style="width:', 'class="green" style="width:1', "bar")

    def test_link(self):
        self.assertFinds("index.html", 'href="progress.html"', 'href="progres.html"', "progres.html")

    def test_anchor(self):
        self.assertFinds("changes.html", "#Nat.add\"", "#Nat.ad\"", "Nat.ad")

    def test_script(self):
        self.assertFinds("how.html", "</main>", "<script></script></main>", "script")

    def test_handler(self):
        self.assertFinds("how.html", "<main", '<main onclick=""', "onclick")

    def test_javascript_file(self):
        names = [Path("assets/site.css"), Path("assets/x.js"), Path("a.mjs"), Path("b.cjs")]
        self.assertEqual(check.script_files(names), names[1:])

    def test_bare_number(self):
        self.assertFinds("how.html", "</main>", "<p>We check 4,242 names.</p></main>", "4,242")


class Figures(unittest.TestCase):
    def test_no_overlap(self):
        specs = sorted((HERE / "figures").glob("*.json"))
        self.assertTrue(specs)
        for spec in specs:
            svg, problems = figures.render(figures.load(spec))
            self.assertEqual(problems, [], spec.name)
            self.assertTrue(svg.startswith("<svg"), spec.name)
            self.assertNotIn("<script", svg)


class Markdown(unittest.TestCase):
    def renderer(self):
        return Renderer(build.Site("abc", "4.37.0", {}), "docs/ROADMAP.md")

    def test_bold_holds_code(self):
        self.assertEqual(self.renderer().inline("**a `b*c` d** e"),
                         "<strong>a <code>b*c</code> d</strong> e")

    def test_links(self):
        r = self.renderer()
        self.assertEqual(r.inline("[x](../README.md#y)"),
                         '<a href="https://github.com/Robertboy18/CertiLean/blob/abc/README.md#y">x</a>')
        self.assertEqual(r.inline("[x](https://robertboy18.github.io/CertiLean/progress.html)"),
                         '<a href="progress.html">x</a>')


@unittest.skipUnless(os.environ.get("SITE_TSV") and os.environ.get("SITE_CENSUS"), "SITE_TSV and SITE_CENSUS")
class Real(unittest.TestCase):
    def test_check(self):
        with tempfile.TemporaryDirectory(prefix="site-test-") as tmp:
            site = build_site(os.environ["SITE_TSV"], os.environ["SITE_CENSUS"], Path(tmp) / "site")
            self.assertEqual(check.Checker(site, os.environ["SITE_TSV"], REPO).run(), [])
            census = Census(read_rows(os.environ["SITE_TSV"]))
            self.assertEqual(lines_over_boxes(graph.svg(census)[0]), [])


if __name__ == "__main__":
    unittest.main()
