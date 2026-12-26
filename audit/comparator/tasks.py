"""Assemble independent Comparator inputs from the two decision benchmarks, and collect its reports."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
from urllib.request import urlopen

HERE = Path(__file__).resolve().parent
BENCH = HERE.parent / "decide"
OUT = HERE.parents[1] / ".lake" / "comparator"
ACK = "T11-005_normalize_fuel_exhaustion.lean"

# Pin the entire file, including all declaration ranges, before using any of it.
SHA256 = {
    "Gowers.lean": "6f3416c158fa8d345433fd42f8989a0c054dfca557ce94401815c8604334ed74",
    "ProjectEuler1.lean": "7ce6caee283a99e01957703b10712ec58a16c071328f50c596cba2176e9b6fb9",
    "P5.lean": "fa24a1613a8528661d0f3fe54faac3da96dd18810c954749f48dd70f445ea503",
    "Build.lean": "d9d675d84b2b3677108b88da7ec0480693e17821fc73dbd0e186b26ec263adcf",
    "Core.lean": "b4928d42bc064f5ceebc4fe92190209c3825c434e87a007558aa9641f5b71acc",
    ACK: "52a6b3da83e5f41223776626bc7ee33824e21db055e0d176eda8ed823633179b",
}

# Source file, definitions needed in both modules, and original proofs (inclusive lines).
PUBLIC = {
    "triples": ("Gowers.lean", [(3, 12)], [(25, 25)]),
    "multiples": ("ProjectEuler1.lean", [(6, 6), (13, 18), (21, 23), (26, 27)], [(43, 43), (69, 69)]),
    "gcd": ("P5.lean", [(2, 17)], [(19, 20)]),
    "tree": ("Build.lean", [(11, 25)], [(29, 29)]),
    "ack": (ACK, [(70, 70), (122, 125)], [(127, 127)]),
}


def source(project, path):
    """Download only a pinned file. Recheck its cached bytes on every use."""
    name = Path(path).name
    cache = OUT / "sources" / name
    url = project["repo"].replace("github.com/", "raw.githubusercontent.com/")
    if cache.is_file():
        data = cache.read_bytes()
    else:
        with urlopen(f"{url}/{project['commit']}/{path}", timeout=60) as response:
            data = response.read()
    if hashlib.sha256(data).hexdigest() != SHA256[name]:
        raise ValueError(f"Unexpected source for {path}. Check {cache} and the pinned revision.")
    if not cache.exists():
        cache.parent.mkdir(parents=True, exist_ok=True)
        cache.write_bytes(data)
    return data.decode().splitlines()


def excerpt(lines, spans):
    return "\n".join("\n".join(lines[a - 1:b]) for a, b in spans) + "\n"


def project_task(task):
    name, definitions, proofs = PUBLIC[task]
    projects = json.loads((BENCH / "native/sources.json").read_text())["projects"]
    [(project, path)] = [(p, f) for p in projects for f in p["files"] if Path(f).name == name]
    lines = source(project, path)
    prefix = excerpt(lines, definitions)
    namespace = re.findall(r"^namespace (.+)$", prefix, re.M)
    if name == "Build.lean":
        core = source(project, "BinTree/Core.lean")
        prefix = excerpt(core, [(1, 5), (15, 17)]) + "end BinTree\n" + prefix
    goals = {}
    for start, end in proofs:
        line = excerpt(lines, [(start, end)]).strip()
        match = re.fullmatch(r"(.+?)\s*:= by\s+native_decide", line, re.S)
        if not match:
            raise ValueError(f"Expected a decision proof at {path}:{start}")
        # Also accept a proposition on the line after its theorem name.
        goals[task + str(start)] = match[1].split(" : ", 1)[-1]
    return prefix, namespace, goals


def lean_tasks():
    """Split by source file and cap the number of distinct C certificates per export."""
    corpus = json.loads((BENCH / "corpus.json").read_text())
    groups = {}
    for g in corpus["goals"]:
        if g["expected"] == "proved":
            groups.setdefault(g["file"], []).append(g)
    for name, goals in groups.items():
        label = "issue" + name if name.isdigit() else name
        for i in range(0, len(goals), 8):
            chunk = {f"Replacement.{label}_{g['line']}": g["statement"] for g in goals[i:i + 8]}
            yield f"{name}-{i // 8}", (corpus["preambles"].get(name, ""), [], chunk)


def collect():
    """Write results.json: the verdicts of each checked.json below OUT, and the hash of the code of
    `certified_decide` in this checkout, which made the proofs."""
    code = subprocess.run([sys.executable, str(BENCH / "native/run.py"), "code"], capture_output=True, text=True,
                          check=True).stdout.split()[0]
    rows = []
    for path in sorted(OUT.glob("*/*/checked.json")):
        data = json.loads(path.read_text())
        steps = data["report"]
        rows.append({"task": path.parts[-3], "mode": path.parts[-2],
                     "theorems": steps["config"]["theorem_names"],
                     "permitted_axioms": steps["config"]["permitted_axioms"],
                     "judgement": data["judgement"], "sandboxed": data["sandboxed"],
                     "compare_statements": steps["compare_statements"]["judgement"],
                     "check_axioms": steps["check_axioms"]["judgement"],
                     "kernels": {k: v["judgement"] for k, v in sorted(steps["kernel_reports"].items())}})
    (HERE / "results.json").write_text(json.dumps({"code": code, "results": rows}, indent=1) + "\n")
    for mode in ("default", "fast"):
        of = [r for r in rows if r["mode"] == mode]
        good = [r for r in of if r["judgement"] == "accepted" and set(r["kernels"].values()) == {"success"}]
        print(f"{mode}: {sum(len(r['theorems']) for r in good)} of {sum(len(r['theorems']) for r in of)} "
              f"theorems in {len(of)} exports accepted by every kernel")


def main():
    lean = dict(lean_tasks())
    names = [*PUBLIC, *lean]
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("task", choices=names, nargs="?")
    parser.add_argument("mode", choices=["+fast"], nargs="?")
    parser.add_argument("--list", action="store_true")
    parser.add_argument("--collect", action="store_true", help="write results.json from the checked exports")
    args = parser.parse_args()
    if args.collect:
        return collect()
    if args.list:
        print(*names, sep="\n")
        return
    if args.task is None:
        parser.error("select a task or use --list")
    prefix, namespace, goals = (project_task(args.task) if args.task in PUBLIC else lean[args.task])
    out = OUT / args.task / ("fast" if args.mode else "default")
    out.mkdir(exist_ok=True, parents=True)
    config = json.loads((HERE / "comparator.json").read_text())
    config.update(solution_module="Solution",
                  theorem_names=[".".join([*namespace, name]) for name in goals])
    (out / "comparator.json").write_text(json.dumps(config, indent=2) + "\n")
    tactic = "certified_decide" + (" +fast" if args.mode else "")
    for module, imports, proof in [
        ("Challenge", (HERE / "Reference.lean").read_text(), "reference_proof"),
        ("Solution", "import CertiLean.Tactic.Decide\nimport CertiLean.Tactic.Axioms\nimport Std\n", tactic),
    ]:
        header = imports + "\nset_option Elab.async false\nset_option maxRecDepth 4000\n"
        statements = "".join(f"theorem {n} : {p} := by {proof}\n" for n, p in goals.items())
        text = header + prefix + statements + "".join(f"end {n}\n" for n in reversed(namespace))
        if module == "Solution":
            text += "#assert_axioms " + " ".join(config["theorem_names"]) + "\n"
        (out / f"{module}.lean").write_text(text)
    print(out)


if __name__ == "__main__":
    main()
