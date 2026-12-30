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
import reports  # noqa: E402
import snapshot  # noqa: E402
from markdown import Renderer  # noqa: E402
from model import FIELDS, WORLDS, Census, assembly_rows, level_percentage, read_rows, witness_calls  # noqa: E402

REPO = HERE.parent.parent
VALIDATOR = "callee: the body validator leaves 1 hole in the body"
NOCODE = "no code of its own: Lean marks it noncomputable and compiles no code for it."
GONE = "not in Lean 4.37: Lean 4.37 has no declaration with this name."


def row(module, name, now, source="", equation="", memory="", assumptions=(), premises=(), blockers=(),
        calls=(), reason="", direct=False):
    lists = [json.dumps(list(x)) if x else "" for x in (assumptions, premises, blockers, calls)]
    proof = "computes" if direct else "refines" if now in {"green", "conditional", "assumed", "initializers"} else ""
    return [module, name, proof, now, source, equation, memory, *lists, reason]


# Every verdict, shared assumptions, missing code and calls in both directions.
ROWS = [
    row("Init.Data.Array.Basic", "Array.allDiff", "red", blockers=["closedRead"], calls=["Init.Core"],
        reason=VALIDATOR),
    row("Init.Data.Array.Basic", "Array.map", "green", source="1"),
    row("Init.Data.Array.Basic", "Array.foldl", "assumed", assumptions=["ExternSpec lean_array_fget",
                                                                               "NoOverflow"]),
    row("Init.Data.Array.Basic", "Array.push", "assumed", assumptions=["NoOverflow"]),
    row("Init.Data.Array.Basic", "Array.back", "assumed", assumptions=["NoOverflow"]),
    row("Init.Data.Array.Lemmas", "Array.size_push", "never", reason=NOCODE),
    row("Init.Core", "Nat.add", "conditional", assumptions=["NoOverflow"],
        premises=["OnceStatics.Warm caller", "1 + n < 2 ^ 31"], calls=["Std.Data.HashMap.Basic"]),
    row("Init.Core", "Function.comp", "conditional", calls=["Std.Data.HashMap.Basic"]),
    row("Init.Core", "id", "green", equation="opaque", memory="1"),
    row("Init.Core", "Prod.map", "red", blockers=["rc", "jp"], calls=["Init.Data.Array.Basic"]),
    row("Init.Core", "Task.bind", "red", reason="extern: implemented by the C function lean_task_bind"),
    row("Init.Core", "_private.Init.Core.0.secret", "green", source="1", direct=True),
    row("Init.Core", "«term_∘_»", "never", reason=NOCODE),
    row("Init.Core", "Nat.oldName", "never", reason=GONE),
    row("Std.Data.HashMap.Basic", "Std.HashMap.insert", "missing"),
    row("Std.Data.HashMap.Basic", "Std.HashMap.erase", "unreported"),
    row("Std.Data.HashMap.Basic", "Std.HashMap.empty", "green", source="1", memory="1"),
    row("Std.Old.Gone", "Std.Old.thing", "never", reason=GONE),
    row("Std.Old.Gone", "Std.Old.other", "never", reason=GONE),
    row("Init.Data.Float", "Float.old", "never", reason=GONE),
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
                   for px, py in sample(d) for x, y, w in boxes)]


class Synthetic(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = Path(tempfile.mkdtemp(prefix="site-test-"))
        cls.tsv = cls.tmp / "census.tsv"
        write_tsv(cls.tsv, ROWS)
        cls.site = build_site(cls.tsv, "HEAD", cls.tmp / "site")
        cls.pages = {p.relative_to(cls.site).as_posix(): p.read_text(encoding="utf-8")
                     for p in cls.site.rglob("*.html")}

    @classmethod
    def tearDownClass(cls):
        shutil.rmtree(cls.tmp)

    def fact(self, page, key):
        values = re.findall(rf'<data value="([^"]*)" data-k="{re.escape(key)}">', self.pages[page])
        self.assertTrue(values, f"{page} shows no {key}")
        return values[0]

    def test_check(self):
        self.assertEqual(check.Checker(self.site, self.tsv, REPO).run(), [])

    def test_level_shares(self):
        # Two checked calls count once. A guarded rejection does not count.
        call = "computes_witness example\n  (call := f 7)\n"
        names = set(witness_calls(call + call.replace("7", "8") + "#guard_msgs in\n" + call.replace("f ", "g ")))
        self.assertEqual(names, {"f"})
        row = ("Init.Core", "_private.Init.Core.0.f")
        self.assertEqual(assembly_rows([row], names, complete=True), {row})
        with self.assertRaisesRegex(ValueError, "ambiguous"):
            assembly_rows([row, ("Init.Other", "f")], names)
        self.assertEqual(level_percentage(1, 33794), "0.003")
        self.assertEqual(level_percentage(33793, 33794), "99.997")
        self.assertEqual(level_percentage(5, 5), "100")
        self.assertEqual(level_percentage(0, 5), "0")
        self.assertEqual(self.fact("progress.html", "lib:Init:sourceBodies/lib:Init:bodies"), "18.18")
        self.assertNotIn("lib:Lake:optimized/lib:Lake:bodies", self.pages["progress.html"])

    def test_proof_scope_labels(self):
        scopes = ("Level 1 · Optimized Lean → C", "Level 2 · Lean source → C", "Level 3 · Lean source → assembly")
        for page in ("index.html", "how.html"):
            for label in scopes:
                self.assertIn(label, self.pages[page])
        for name, html in self.pages.items():
            # A number must never label the wrong span, especially in a generated verdict.
            for i, path in enumerate(scopes, start=1):
                label = path.split(" · ", 1)[1]
                for number in re.findall(rf"Level (\d+) · {label}", html):
                    self.assertEqual(number, str(i), name)
            self.assertNotRegex(html, r"(?i)>(?:level[ -]\(?[123]\)?)</", name)
        self.assertIn(scopes[1], self.pages["coverage/Init/Data/Array.html"])

    def test_green_does_not_imply_a_refinement_theorem(self):
        # A direct source proof and a refinement can both receive the green verdict.
        core = self.pages["coverage/Init/Core.html"]
        direct = core.split('id="_private.Init.Core.0.secret"', 1)[1].split("</li>", 1)[0]
        self.assertNotIn("Level 1", direct)
        self.assertIn("Level 2 · Lean source → C", direct)
        self.assertIn("Level 1 · Optimized Lean → C", core)
        self.assertEqual(self.fact("progress.html", "direct"), "1")
        self.assertNotIn("Level 1 only", self.pages["progress.html"])
        census = Census(read_rows(self.tsv))
        for detail in (False, True):
            guide = snapshot.summary(census.facts, "abc", "test", detail)
            level1 = next(line for line in guide.splitlines() if line.startswith("| Level 1"))
            self.assertIn("`refines`", level1)
            self.assertNotIn("%", level1)
            self.assertIn("**64.29%** of compilation targets have a proof", guide)
            self.assertIn("**28.57%** are green", guide)

    def test_companion_refinement_requires_its_own_statement(self):
        claim = {"theorem": "f.certified.refines_program", "premises": ["CountsReady entry"]}
        row = {"status": "certified", "certificate": "computes", "listedClaims": [claim]}
        self.assertEqual(reports.companion(row), {})
        row["bodyRefinement"] = claim["theorem"]
        self.assertEqual(reports.companion(row), claim)
        for other in ([], [claim, claim], [{"theorem": "f.certified.again.refines"}]):
            with self.assertRaises(ValueError):
                reports.companion(dict(row, listedClaims=other))

    def test_external_providers_are_references_only(self):
        target = dict(providerModule="A", provider="f")
        direct = reports.boundary("lean_f", dict(target, forwarded=False))
        self.assertEqual(direct, dict(boundary="export", **target))
        self.assertEqual(reports.boundary("lean_f", dict(target, forwarded=True)),
                         dict(boundary="forwarder", **target))
        self.assertEqual(reports.boundary("lean_f", {"rejected": "type mismatch"}),
                         {"boundary": "mismatch", "providerError": "type mismatch"})
        self.assertEqual(reports.boundary("log2f", None), {"boundary": "math"})
        self.assertEqual(reports.boundary("lean_f", None), {"boundary": "foreign"})
        self.assertNotIn("every Lean body", self.pages["index.html"])

    def test_green_and_assumed_apart(self):
        for page in ("index.html", "how.html"):
            for key in ("green", "assumed", "given", "initializers", "green_source"):
                self.assertNotIn(f'data-k="{key}"', self.pages[page])
            self.assertNotIn('id="plot-coverage"', self.pages[page])
        self.assertEqual(self.fact("progress.html", "green"), "4")
        self.assertEqual(self.fact("progress.html", "assumed"), "3")
        self.assertEqual(self.fact("progress.html", "green/names"), f"{100 * 4 / 14:.2f}", "of the names that can be proved")

    def test_given_and_initializers(self):
        self.assertEqual(self.fact("progress.html", "given"), "unknown")
        rows = ROWS + [row("Init.Core", "Once.value", "initializers")]
        tsv = self.tmp / "extended.tsv"
        flags = ["1" if r[1] in ("Array.map", "Once.value") else "0" for r in rows]

        def write():
            lines = ["\t".join(FIELDS + ("given",))]
            lines.extend("\t".join(r + [f]) for r, f in zip(rows, flags))
            tsv.write_text("\n".join(lines) + "\n", encoding="utf-8")

        write()
        site = build_site(tsv, "HEAD", self.tmp / "extended")
        self.assertEqual(check.Checker(site, tsv, REPO).run(), [])
        html = (site / "progress.html").read_text()
        for key, count in (("green", 4), ("given", 1), ("initializers", 1)):
            self.assertIn(f'<data value="{count}" data-k="{key}">', html)
        self.assertIn("1 initializers", (site / "progress.html").read_text())
        self.assertIn("Once.value", (site / "coverage/Init/Core.html").read_text())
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
        self.assertNotIn("given:worlds", (self.site / "progress.html").read_text())
        rows = ROWS + [row("Init.Core", "Array.any", "green")]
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
        html = (site / "progress.html").read_text()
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
        rows = ROWS + [row("Init.Core", f"Array.{name}", "green") for name in ("any", "all", "find", "count")]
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
        html = (site / "progress.html").read_text()
        for key, count in (("given", 5), ("given:worlds", 5), ("given:certified", 2), ("given:program", 1)):
            self.assertIn(f'<data value="{count}" data-k="{key}">', html)
        core = (site / "coverage/Init/Core.html").read_text()
        for text in build.SECOND_CLAIM.values():
            self.assertIn(text, core + (site / "coverage/Init/Data/Array.html").read_text())
        kinds["Array.all"] = ""
        write()
        self.assertEqual(Census(read_rows(tsv)).facts["given:certified"], "unknown")
        self.assertTrue(any("given:certified" in p for p in check.Checker(site, tsv, REPO).run()))
        self.assertNotIn("given:certified", (build_site(tsv, "HEAD", self.tmp / "unknown") / "progress.html").read_text())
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
        self.assertIn("assumes <code>NoOverflow</code>", self.pages["coverage/Init/Data/Array.html"])

    def test_columns(self):
        self.assertEqual(self.fact("progress.html", "conditional"), "2")
        self.assertEqual(self.fact("progress.html", "red"), "3")
        self.assertEqual(self.fact("progress.html", "never"), "6")
        self.assertEqual(self.fact("progress.html", "names"), "14")
        self.assertEqual(self.fact("progress.html", "unmeasured"), "2")
        self.assertEqual(self.fact("progress.html", "source"), "3")
        self.assertEqual(self.fact("progress.html", "equation"), "1")
        self.assertEqual(self.fact("progress.html", "memory"), "2")
        self.assertEqual(self.fact("coverage/Init/Core.html", "g:Init.Core:names"), "6")

    def test_source_index(self):
        self.assertEqual(self.fact("progress.html", "green_source"), "3")
        page = self.pages["source.html"]
        for name in ("Array.map", "_private.Init.Core.0.secret", "Std.HashMap.empty"):
            self.assertIn(f'#{name}"', page)
        for name in ("Array.push", "Nat.oldName", "id"):
            self.assertNotIn(f'#{name}"', page)
        assumed = ROWS + [row("Init.Core", "FromAssumption", "assumed",
                              assumptions=["NoOverflow"], source="1")]
        path = self.tmp / "source.tsv"
        write_tsv(path, assumed)
        c = Census(read_rows(path))
        self.assertEqual((c.facts["green_source"], c.facts["source"]), (3, 4))
        self.assertEqual(c.facts["a:Init.Core:green_source"], 1)

    def test_readme_examples(self):
        home, start = [re.sub(r"<[^>]*>", "", self.pages[page]) for page in ("index.html", "start.html")]
        for text in ("Before CertiLean", "With CertiLean", "#certilean bubbleSort",
                     "Comparator", "certified_decide", "#certilean addOne"):
            self.assertIn(text, home)
        for text in ("#certilean bubbleSort", "#certilean bubblePass", "#certilean outOfOrder",
                     "#check bubbleSortC", "#check sortedPermutationC", "outOfOrder.certified.total"):
            self.assertIn(text, start)
        for page in (home, start):
            self.assertIn("#certilean f", page)
            self.assertIn("Infoview", page)
            self.assertIn("axioms", page)
            self.assertIn("[1, 2, 2, 4, 7]", page)
        self.assertIn("lists of any length", home)
        self.assertIn("every pair", self.pages["assembly.html"])
        for snippet in ("lake update certiLean", "certified_run", "#assert_axioms checkSum64"):
            self.assertIn(snippet, self.pages["start.html"])

    def test_areas(self):
        path = self.tmp / "areas.tsv"
        write_tsv(path, ROWS + [row(f"Init.N{i}", f"Fn{i}", "green", source="1")
                                for i in range(10)])
        c = Census(read_rows(path))
        rows = list(snapshot.area_counts(c.facts.__getitem__, c.area_modules))
        self.assertEqual(rows[-1][0], "Other areas")
        self.assertEqual(rows[0][1], tuple(map(sum, zip(*(counts for _, counts in rows[1:])))))
        self.assertEqual(rows[0][1], (14, 13, 24))

    def test_guide_section(self):
        old = f"A{snapshot.START}old{snapshot.END}B"
        updated = snapshot.replace_section(old, "new")
        self.assertEqual(updated, f"A{snapshot.START}\n\nnew\n\n{snapshot.END}B")
        self.assertEqual(snapshot.replace_section(updated, "new"), updated)
        for broken in ("", old * 2, snapshot.END + snapshot.START):
            with self.assertRaises(ValueError):
                snapshot.replace_section(broken, "new")

    def test_regressions(self):
        census = Census(read_rows(self.tsv))
        baseline = {"Array.push", "Nat.add", "Std.Old.thing", "_private.Init.Core.0.secret"}
        regressions = {r.name for r in census.rows if r.name in baseline and r.now != "green"}
        self.assertNotIn("regressions", census.facts)
        self.assertNotIn("change", FIELDS)
        self.assertNotIn("changes.html", self.pages)
        for html in self.pages.values():
            self.assertNotIn("December 19", html)
            self.assertNotIn('id="changes"', html)
        for name in ("Array.push", "Nat.add", "Std.Old.thing", "_private.Init.Core.0.secret"):
            self.assertEqual(name in regressions, name in ("Array.push", "Nat.add"), name)
        self.assertIn("Prod.map", self.pages["coverage/Init/Core.html"])

    def test_never(self):
        page = self.pages["never.html"]
        for reason, count in ((NOCODE, 2), (GONE, 4)):
            why, text = reason.split(": ", 1)
            self.assertEqual(self.fact("never.html", f"never:{why}"), str(count))
            self.assertEqual(page.count(text), count)
        tsv = self.tmp / "not-done-yet.tsv"
        write_tsv(tsv, ROWS + [row("Init.Core", "hard", "never", reason="too hard: nobody has done it yet")])
        with self.assertRaisesRegex(ValueError, "class of reasons"):
            read_rows(tsv)
        for name in ("Array.size_push", "«term_∘_»", "Nat.oldName", "Std.Old.thing", "Std.Old.other", "Float.old", "id"):
            self.assertIn(f"<code>{build.esc(name)}</code>", page)
        for name in ("Std.HashMap.insert", "Std.HashMap.erase", "Task.bind"):
            self.assertNotIn(name, page, "not measured and red can still be proved")
        self.assertNotIn("Float.old", self.pages["progress.html"])
        for name, html in self.pages.items():
            if name.startswith("coverage/"):
                self.assertNotRegex(html, "Nat.oldName|Array.size_push|Float.old", name)
        self.assertNotIn("coverage/Std/Old.html", self.pages)
        self.assertIn('href="../never.html#Std.Old.thing"', self.pages["names/O.html"])

    def test_pages(self):
        expected = {"index.html", "how.html", "assembly.html", "compare.html", "progress.html", "roadmap.html",
                    "start.html", "never.html", "coverage/Init/Core.html",
                    "coverage/Init/Data/Array.html", "coverage/Std/Data/HashMap.html"}
        self.assertLessEqual(expected, set(self.pages))
        self.assertEqual({p for p in self.pages if p.startswith("names/")},
                         {"names/A.html", "names/F.html", "names/H.html", "names/I.html", "names/N.html",
                          "names/O.html", "names/P.html", "names/S.html", "names/T.html"})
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

    def test_graph_all_calls_and_groups(self):
        rows = ROWS + [
            row("Init.Core", "More", "red",
                calls=["Init.Meta", "Init.Meta", "Init.Data.Array.Basic", "Init.Core", "Other.Unlisted"]),
            row("Init.Core", "Extra", "assumed", calls=["Init.Meta"]),
            row("Init.Meta", "Meta", "green", calls=["Init.Core"]),
            row("Std.Async", "Async", "green")]
        table = self.tmp / "all-calls.tsv"
        write_tsv(table, rows)
        census = Census(read_rows(table))
        svg, _, arrows, rest = graph.svg(census)
        self.assertEqual([e for e in arrows if e[0] == "Init.Core"],
                         [("Init.Core", "Init.Data.Array", 2), ("Init.Core", "Init.Meta", 2),
                          ("Init.Core", "Std.Data.HashMap", 2)])
        self.assertEqual(rest, ["Std.Async"])
        self.assertIn(("Init.Meta", "Init.Core", 1), arrows)
        self.assertNotIn(("Init.Meta", "Init.Core", 1), graph.edges(census, open_only=True))
        self.assertIn(("Init.Core", "Init.Meta", 1), graph.edges(census, open_only=True))
        self.assertEqual(svg.count("data-group="), len(census.groups))
        self.assertIn('data-group="Std.Async"', svg)
        self.assertEqual(svg.count("data-from="), len(arrows))
        self.assertIn(f'<rect x="{graph.MARGIN:.1f}" y="{graph.MARGIN:.1f}"', svg)
        self.assertEqual(lines_over_boxes(svg), [])

    def test_graph_two_directions(self):
        rows = [row("Init.Core", "Caller", "green", calls=["Init.Meta"]),
                row("Init.Meta", "Callee", "green", calls=["Init.Core"])]
        table = self.tmp / "cycle.tsv"
        write_tsv(table, rows)
        svg, _, arrows, rest = graph.svg(Census(read_rows(table)))
        self.assertEqual(rest, [])
        self.assertEqual(arrows, [("Init.Core", "Init.Meta", 1), ("Init.Meta", "Init.Core", 1)])
        forward, back = [sample(d) for d in re.findall(r'<path d="(M[^"]+)" fill="none"', svg)]
        self.assertLess(forward[0][1], forward[-1][1])
        self.assertGreater(back[0][1], back[-1][1])
        self.assertNotEqual(forward[0], back[-1])
        self.assertNotEqual(forward[-1], back[0])

    def test_graph_no_calls(self):
        rows = [r.copy() for r in ROWS]
        for r in rows:
            r[FIELDS.index("calls")] = ""
        table = self.tmp / "no-calls.tsv"
        write_tsv(table, rows)
        census = Census(read_rows(table))
        svg, tsv, arrows, rest = graph.svg(census)
        self.assertEqual(tsv, "group\twaits on\tcalls\n")
        self.assertEqual(arrows, [])
        self.assertEqual(rest, sorted(census.groups))
        for g in rest:
            self.assertIn(f'<a href="coverage/{g.replace(".", "/")}.html" data-group="{g}">', svg)
        site = build_site(table, "HEAD", self.tmp / "no-calls")
        self.assertEqual(check.Checker(site, table, REPO).run(), [])


class Interactive(unittest.TestCase):
    """Search is static data. Only the two pinned assets may execute."""

    def setUp(self):
        tmp = tempfile.TemporaryDirectory(prefix="site-interactive-")
        self.addCleanup(tmp.cleanup)
        root = Path(tmp.name)
        self.tsv = root / "census.tsv"
        write_tsv(self.tsv, ROWS)
        builder = Build(REPO, self.tsv, "HEAD", interactive=True)
        builder.site.api = True
        builder.reference = build.reference.Reference({
            "CertiLean": {"docs": ["# A <script> tag"], "imports": ["CertiLean.Tactic.Axioms"],
                          "entries": [["theorem", "CertiLean.«a < b»", "a < b", "See `b`.", 1, 2]],
                          "path": "CertiLean.lean"},
            "CertiLean.Tactic.Axioms": {"docs": [], "imports": [],
                                        "entries": [["def", "b", "b : Nat", "", 1, 1]],
                                        "path": "CertiLean/Tactic/Axioms.lean"}})
        self.site = builder.build(root / "site")

    def check(self):
        return check.Checker(self.site, self.tsv, REPO).run()

    def test_results(self):
        self.assertEqual(self.check(), [])
        index = json.loads((self.site / "search.json").read_text())
        self.assertEqual(len(index["coverage"]), len(ROWS))
        self.assertEqual(len(index["declarations"]), 2)
        self.assertEqual(len(index["modules"]), 2)
        html = (self.site / "api/CertiLean.html").read_text()
        self.assertIn("&lt;script&gt;", html)
        self.assertIn('href="../api/CertiLean/Tactic/Axioms.html#d-b"', html)
        self.assertIn("CertiLean.lean#L1-L2", html)
        deep = (self.site / "api/CertiLean/Tactic/Axioms.html").read_text()
        self.assertIn('href="../../../api.html"', deep)
        self.assertIn('src="../../../assets/search.js"', deep)
        self.assertIn('href="#d-b"', deep)
        self.assertIn('src="assets/moved.js"', (self.site / "404.html").read_text())
        self.assertFalse(any(p.name.startswith(("api-", "progress-", "names-"))
                             for p in self.site.glob("*.html")))

    def test_tampering(self):
        start = self.site / "start.html"
        start.write_text(start.read_text().replace('id="retry"', 'id="missing"'))
        self.assertIn("bad guide link for certified_run", "\n".join(self.check()))
        for name in ("assets/search.js", "search.json", "api/CertiLean.html"):
            with (self.site / name).open("a") as f:
                f.write(" ")
        graph = self.site / "graph.html"
        graph.write_text(graph.read_text().replace("</script>", "unexpected()</script>", 1))
        failures = "\n".join(self.check())
        for why in ("JavaScript file", "index differs", "reference differs", "inline script"):
            self.assertIn(why, failures)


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

    def test_published_figures(self):
        self.assertFinds("assets/levels.svg", "Lean bodies", "All functions", "published coverage")
        self.assertFinds("assets/coverage.svg", "All areas", "Some areas", "published coverage")
        self.assertFinds("coverage/report.md", "**64.29%**", "**99%**", "published coverage")

    def test_figure(self):
        self.assertFinds("progress.html", ">All areas</text>", ">Some areas</text>", "coverage figure")
        self.assertFinds("index.html", ">decide +kernel</text>", ">decide</text>", "goals figure")

    def test_source_index(self):
        self.assertFinds("source.html", '#Array.map"', '#Array.push"', "source index")

    def test_graph(self):
        self.assertFinds("graph.tsv", "Init.Core\tStd.Data.HashMap\t2", "Init.Core\tStd.Data.HashMap\t3",
                         "directed call counts")
        self.assertFinds("progress.html", 'data-calls="2"', 'data-calls="1"', "graph call count")
        self.assertFinds("graph.html", 'data-open="2"', 'data-open="0"', "graph call count")
        self.assertFinds("graph.html", 'data-group="Init.Core"', 'data-group="Unknown"', "graph groups")
        self.assertFinds("progress.html", 'marker-end="url(#dep-arrow)"', "", "graph endpoints")
        self.assertFinds("progress.html", 'id="dep-arrow-from"', 'id="no-arrow"', "graph arrowheads")
        self.assertFinds("graph.html", "No outgoing calls listed", "", "text list of calls")

    def test_link(self):
        self.assertFinds("index.html", 'href="progress.html"', 'href="progres.html"', "progres.html")

    def test_anchor(self):
        self.assertFinds("names/N.html", "#Nat.add\"", "#Nat.ad\"", "Nat.ad")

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
