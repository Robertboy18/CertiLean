"""Check the conditional verdicts in a directory of certify JSON reports.

Each MODULE.json can be a full report or the selection named below.
Missing modules are read from sample/ in the same directory.
"""

import json
import sys
from pathlib import Path


# An existing premise must remain on the main claim or on a listed theorem.
cases = [
    ("Init.Control.Except", "Except.toOption", "ImageUnshared"),
    ("Init.Data.List.Sort.Basic",
     "_private.Init.Data.List.Sort.Basic.0.List.mergeSort.match_1.splitter", "ParametersSpines"),
    ("Init.Data.ByteArray.Basic", "ByteArray.instInhabited", "GroundStatics.Placed"),
    ("Init.Data.List.Basic", "List.findSome?", "ApplicationsReturnConstructors"),
    ("Init.Data.Nat.Internal.Linear", "Nat.Internal.Linear.Poly.isNum?", "ParametersShaped"),
    ("Std.Time.DateTime.Timestamp", "Std.Time.Timestamp.addMilliseconds", "HeapImage.WellFormed"),
    ("Init.Data.Format.Basic", "Std.Format.indentD", "OnceStatics.Warm"),
    ("Init.Data.Format.Basic", "Std.Format.FlattenAllowability.shouldFlatten", "ParametersRepresent"),
    ("Init.Data.ByteArray.Basic", "ByteArray.fastAppend", "ByteWrite.Tied"),
]


def check(directory):
    for module, name, premise in cases:
        path = directory / (module + ".json")
        if not path.exists():
            path = directory / "sample" / path.name
        report = json.loads(path.read_text())
        row = next(e for e in report["functions"] if e["name"] == name)
        assert row["status"] == "certified", name
        listed = row.get("listedClaims", [])
        assert any(premise in p for c in [row, *listed] for p in c.get("premises", [])), name
        if premise == "ParametersRepresent":
            assert not row.get("premises") and not row.get("argumentDomains"), name
            assert name + ".certified.refines_counted_reached_complete" in row["theorems"], name
        elif premise in {"ImageUnshared", "ParametersShaped", "ParametersSpines",
                         "ApplicationsReturnConstructors", "GroundStatics.Placed"}:
            assert any(premise in p for p in row["premises"]), name
            assert any(c["role"] == "refines_counted_reached" for c in listed), name
        elif premise == "OnceStatics.Warm":
            # The cell proof already supplied this theorem as a dependency.
            assert name + ".certified.refines_reached" in row["theorems"], name
            assert any(c["role"] == "initialCells" for c in listed), name
        elif premise == "ByteWrite.Tied":
            # A byte writer keeps its specialized caller premise. Reached memories alone
            # cannot justify replacing it for arbitrary caller buffers.
            assert row["premises"] == ["ByteWrite.Tied caller"], name
            roles = {c["role"]: c for c in listed}
            assert "built" not in roles, name
            assert roles["refines_counted_reached"]["premises"] == [], name
            assert [p.split()[0] for p in roles["refines_counted"]["premises"]] == [
                "CountsReady", "MpzTied", "PayloadTie", "ByteSpace", "ByteOwner"
            ], name
        print(name, "ok")


if __name__ == "__main__":
    check(Path(sys.argv[1]))
