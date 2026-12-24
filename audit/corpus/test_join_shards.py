"""Invariants of join_shards.py independent of the cost of a Lean run."""

import importlib.util
from pathlib import Path
import unittest

script = Path(__file__).resolve().parents[2] / "scripts" / "join_shards.py"
spec = importlib.util.spec_from_file_location("join_shards", script)
shards = importlib.util.module_from_spec(spec)
spec.loader.exec_module(shards)


def shard(index, *names):
    return dict(module="M", shard=f"{index}/2", certified=len(names), notCertified=0,
                trusted=dict(axioms=["propext"], csimp=[], externs=[], initializerExterns=[],
                             tableBodies=[], otherModuleCalls=[]),
                trustPolicy=dict(standardOnly=True, extra=[]),
                functions=[dict(name=n, nameComponents=[n], status="certified") for n in names])


class JoinShards(unittest.TestCase):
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
        self.assertNotIn("shard", result)

    def test_world_scope(self):
        for field in ("localWorld", "closureWorld"):
            with self.subTest(field=field):
                a, b = shard(1, "a"), shard(2, "b")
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
        for reports in ([], [shard(1)], [shard(1), shard(1)], [shard(1), shard(2, "a")],
                        [shard(1, "a"), shard(2, "a")], [shard(1, "b"), shard(2, "a")],
                        [shard(1), dict(shard(2), auxiliaries=[])]):
            with self.subTest(reports=reports), self.assertRaises(ValueError):
                shards.join("M", reports)

    def test_same_spelling(self):
        a, b = shard(1, "#a.b"), shard(2, "#a.b")
        b["functions"][0]["nameComponents"] = ["#a", "b"]
        self.assertEqual(len(shards.join("M", [a, b])["functions"]), 2)
