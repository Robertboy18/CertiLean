"""Check a linked counted certificate in a full or focused Init.Notation report."""

import json
import sys
from pathlib import Path

from census import stated_assumptions


def check(path):
    report = json.loads(Path(path).read_text())
    assert report["module"] == "Init.Notation"
    name = "«_aux_Init_Notation___macroRules_prec(_)_1»"
    row = next(entry for entry in report["functions"] if entry["name"] == name)
    assert row["status"] == "certified", row.get("lastPasses")
    assert "Lean.Name.str._override" in row["linkedCallees"]
    # A linked function calls these two, and the function of this module does not.
    assert {"lean_name_eq (Lean.Name.beq)", "lean_string_hash (String.hash)"} <= set(row["externs"])
    # The C file has the bodies of the linked functions, so none of them is a call without a body.
    assert not set(row["linkedCallees"]) & set(row["otherModuleCalls"])
    assert not stated_assumptions(row) and not row.get("argumentDomains")
    assert set(row["axioms"]) <= {"propext", "Classical.choice", "Quot.sound"}
    prefix = f"{name}.certified.refines"
    assert {prefix, prefix + "_reached_complete"} <= set(row["theorems"])
    claims = {claim["theorem"]: claim for claim in row["listedClaims"]}
    assert claims[prefix + "_reached_complete"]["role"] == "reached"
    # The function takes syntax, which can hold strings and arrays. So its principal claims have premises
    # about these in the caller's memory. The claim over held heaps (docs/TRUST.md) needs only the statics.
    built = claims[prefix + "_built"]
    assert built["role"] == "built" and set(built["premises"]) <= {"StaticValues.PlacedAt caller"}
    initial = claims[prefix + "_initial_statics"]
    assert initial["role"] == "initialStatics"
    assert all(premise.startswith("only from the start of the program") for premise in initial["premises"])
    print(name, "ok")


if __name__ == "__main__":
    check(sys.argv[1])
