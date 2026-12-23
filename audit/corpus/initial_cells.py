"""Check the six linked readers in two full or focused certify JSON reports."""

import json
import sys
from pathlib import Path


def check(paths):
    reports = [json.loads(Path(path).read_text()) for path in paths]
    by_module = {report["module"]: report["functions"] for report in reports}
    for kind in ("Timestamp", "WallTime"):
        rows = by_module[f"Std.Time.DateTime.{kind}"]
        by_name = {row["name"]: row for row in rows}
        for unit in ("Days", "Hours", "Minutes"):
            name = f"Std.Time.{kind}.sub{unit}"
            row = by_name[name]
            assert row["status"] == "certified", name
            for claim in ("refines", "refines_reached", "refines_initial_cells"):
                assert f"{name}.certified.{claim}" in row["theorems"], name
            assert not row.get("premises") and not row.get("assumptions"), name
            assert not row.get("initializersRun"), name
            assert set(row.get("argumentDomains", [])) <= {"reachedNumbers"}, name
            print(name, "ok")


if __name__ == "__main__":
    check(sys.argv[1:])
