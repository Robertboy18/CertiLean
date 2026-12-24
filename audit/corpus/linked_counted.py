"""Check a linked counted certificate in a full or focused Init.Notation report."""

import json
import sys
from pathlib import Path


def check(path):
    report = json.loads(Path(path).read_text())
    assert report["module"] == "Init.Notation"
    name = "«_aux_Init_Notation___macroRules_prec(_)_1»"
    row = next(entry for entry in report["functions"] if entry["name"] == name)
    assert row["status"] == "certified", row.get("lastPasses")
    assert "Lean.Name.str._override" in row["linkedCallees"]
    assert not row.get("assumptions") and not row.get("argumentDomains")
    assert set(row["axioms"]) <= {"propext", "Classical.choice", "Quot.sound"}
    prefix = f"{name}.certified.refines"
    assert {prefix, prefix + "_reached_complete"} <= set(row["theorems"])
    claims = {claim["theorem"]: claim for claim in row["listedClaims"]}
    reached = claims[prefix + "_reached_complete"]
    assert reached["role"] == "reached"
    assert set(reached["premises"]) <= {"StaticValues.PlacedAt caller"}
    initial = claims[prefix + "_initial_statics"]
    assert initial["role"] == "initialStatics" and not initial["premises"]
    print(name, "ok")


if __name__ == "__main__":
    check(sys.argv[1])
