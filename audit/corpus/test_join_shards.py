"""Invariants of join_shards.py independent of the cost of a Lean run."""

import importlib.util
from pathlib import Path
import unittest

script = Path(__file__).resolve().parents[2] / "scripts" / "join_shards.py"
spec = importlib.util.spec_from_file_location("join_shards", script)
shards = importlib.util.module_from_spec(spec)
spec.loader.exec_module(shards)


def shard(index, *names, all=("a", "b", "c")):
    """The report of the shard `index` of two, for a module with the functions `all`, each a name of one component
    or a list of components."""
    return dict(module="M", shard=f"{index}/2", certified=len(names), notCertified=0,
                allFunctions=dict(number=len(all), digest=shards.digest([n] if isinstance(n, str) else n for n in all)),
                trusted=dict(axioms=["propext"], csimp=[], externs=[], initializerExterns=[],
                             tableBodies=[], otherModuleCalls=[]),
                trustPolicy=dict(standardOnly=True, extra=[]),
                functions=[dict(name=n, nameComponents=[n], status="certified") for n in names])


class JoinShards(unittest.TestCase):
    def test_auxiliary_work(self):
        odd, even = shard(1, "a", "c"), shard(2, "b")
        for n, part in enumerate((odd, even)):
            part["auxiliaries"] = [dict(name="aux", status="certified", blockers=[], work=dict(ms=n))]
        joined = shards.join("M", iter((even, odd)))["auxiliaries"][0]
        self.assertEqual(even["auxiliaries"][0]["work"], {"ms": 1})
        self.assertEqual(joined["workByShard"], {"1/2": {"ms": 0}, "2/2": {"ms": 1}})
        self.assertNotIn("work", joined)
        for key, value in (("name", "other"), ("status", "not certified"), ("blockers", ["call"])):
            changed = dict(even, auxiliaries=[{**even["auxiliaries"][0], key: value}])
            with self.subTest(key=key), self.assertRaisesRegex(ValueError, "module checks differ"):
                shards.join("M", [odd, changed])
        with self.assertRaisesRegex(ValueError, "module checks differ"):
            shards.join("M", [odd, dict(even, trustPolicy=dict(standardOnly=False, extra=["x"]))])
        del even["auxiliaries"][0]["work"]
        with self.assertRaisesRegex(ValueError, "module checks differ"):
            shards.join("M", [odd, even])

    def test_report_order(self):
        odd, even = shard(1, "a", "c"), shard(2, "b")
        odd["functions"][0]["tableBodies"] = ["x", "y"]
        odd["functions"][1]["externs"] = ["last"]
        even["functions"][0]["externs"] = ["x"]
        odd["trusted"].update(tableBodies=["x", "y"], externs=["last"])
        even["trusted"].update(externs=["x"])
        result = shards.join("M", [even, odd])
        self.assertEqual([f["name"] for f in result["functions"]], ["a", "b", "c"])
        self.assertEqual(result["trusted"]["externs"], ["x", "last"])
        self.assertEqual(result["trusted"]["tableBodies"], ["y"])
        self.assertEqual(result["certified"], 3)
        self.assertFalse({"shard", "allFunctions"} & result.keys())

    def test_world_scope(self):
        for field in ("localWorld", "closureWorld"):
            with self.subTest(field=field):
                a, b = shard(1, "a", all="ab"), shard(2, "b", all="ab")
                b["functions"][0][field] = {"claim": "b.world"}
                with self.assertRaisesRegex(ValueError, "trust summary"):
                    shards.join("M", [a, b])
                scope = ("Trusted call lists cover ordinary entries only. "
                         "Additional closure world calls are excluded.")
                b["trusted"]["callScope"] = scope
                self.assertEqual(shards.join("M", [a, b])["trusted"]["callScope"], scope)

    def test_axiom_order(self):
        first, second = shard(1, "a", "c"), shard(2, "b")
        first["functions"][1]["axioms"] = ["Quot.sound"]
        second["functions"][0]["axioms"] = ["Classical.choice"]
        first["trusted"]["axioms"].insert(0, "Quot.sound")
        second["trusted"]["axioms"].insert(0, "Classical.choice")
        result = shards.join("M", [first, second])
        self.assertEqual(result["trusted"]["axioms"], ["Classical.choice", "Quot.sound", "propext"])

    def test_invalid_partitions(self):
        none = dict(all=())
        for reports, error in (
                ([], "missing shards"), ([shard(1, **none)], "missing shards"),
                ([shard(1, **none), shard(1, **none)], "duplicate shard"),
                ([shard(1, all="a"), shard(2, "a", all="a")], "0 rows|1 rows"),
                ([shard(1, "a", all="aa"), shard(2, "a", all="aa")], "duplicate function"),
                ([shard(1, "b", all="ba"), shard(2, "a", all="ba")], "out of order"),
                ([shard(1, **none), dict(shard(2, **none), auxiliaries=[])], "module checks differ")):
            with self.subTest(error=error), self.assertRaisesRegex(ValueError, error):
                shards.join("M", reports)

    def test_all_functions(self):
        """Shards of a module that got another function, lost one or has another name do not join."""
        old, new = shard(1, "f", all="fg"), shard(2, "g", all="fgh")
        with self.assertRaisesRegex(ValueError, "other functions in shard 2/2"):
            shards.join("M", [old, new])
        for first, second, all, error in (("f", "g", "fgh", "2 rows for 3 of 3"), ("f", "h", "fg", "not the functions")):
            with self.subTest(all=all), self.assertRaisesRegex(ValueError, error):
                shards.join("M", [shard(1, first, all=all), shard(2, second, all=all)])
        self.assertEqual(len(shards.join("M", [shard(1, "f", "h", all="fgh")], ["2/2"])["functions"]), 2)
        with self.assertRaisesRegex(ValueError, "1 rows for 2 of 3"):
            shards.join("M", [shard(1, "f", all="fgh")], ["2/2"])
        with self.assertRaises(KeyError):
            shards.join("M", [{k: v for k, v in part.items() if k != "allFunctions"} for part in (old, new)])

    def test_digest(self):
        """The value that tests/CertiLeanTest/Certify/ReportRoot.lean has for the function of certify."""
        self.assertEqual(shards.digest([["f"], ["Nat", "a b"], ["μ", 7, "x"]]), "15864856598250956333")
        self.assertEqual(len({shards.digest([name]) for name in (["a", "b"], ["a.b"], ["a", 1], ["a", "1"])}), 4)

    def test_same_spelling(self):
        a, b = (shard(k, "#a.b", all=("#a.b", ["#a", "b"])) for k in (1, 2))
        with self.assertRaisesRegex(ValueError, "duplicate function"):
            shards.join("M", [a, b])
        b["functions"][0]["nameComponents"] = ["#a", "b"]
        self.assertEqual(len(shards.join("M", [a, b])["functions"]), 2)
        a["functions"], b["functions"] = b["functions"], a["functions"]
        with self.assertRaisesRegex(ValueError, "not the functions"):
            shards.join("M", [a, b])
