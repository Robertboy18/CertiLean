"""Checks the imports of the library against the layer order of docs/LAYERS.md.

`python3 -I scripts/layers.py [TREE]` reads the numbered list of layers and the table of exceptions in docs/LAYERS.md. A module
`CertiLean.L.…` belongs to the layer `L` and imports modules of `L` and of the layers before it. The script fails on every other import that
the table does not list, on an exception that no import needs, on a layer that the list does not name, and on a library module that imports
`CertiLeanExamples`."""
from pathlib import Path
import os
import re
import sys

tree = sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(os.path.abspath(__file__)), "..")
text = open(os.path.join(tree, "docs", "LAYERS.md")).read()
order = re.findall(r"^\d+\. `(\w+)`", text, re.M)
rank = {layer: i for i, layer in enumerate(order)}
listed = set(re.findall(r"^\| `(CertiLean[\w.]*)` \| `(CertiLean[\w.]*)` \|", text, re.M))
errors, used = [], set()
imports = {}


def dependencies(path):
    return re.findall(r"^(?:(?:public|meta) )*import (?:all )?(CertiLean\w*(?:\.\w+)*)\b",
                      Path(path).read_text(), re.M)


imports["CertiLean"] = dependencies(Path(tree) / "CertiLean.lean")

if not order:
    errors.append("docs/LAYERS.md lists no layer")
for folder, _, files in os.walk(os.path.join(tree, "CertiLean")):
    for file in sorted(files):
        if not file.endswith(".lean"):
            continue
        path = os.path.join(folder, file)
        module = os.path.relpath(path, tree)[:-5].replace(os.sep, ".")
        layer = module.split(".")[1]
        if layer not in rank:
            errors.append(f"{module}: no layer {layer}")
            continue
        imports[module] = dependencies(path)
        for name in imports[module]:
            if name.startswith("CertiLeanExamples"):
                errors.append(f"{module} imports the example {name}")
            elif name.startswith("CertiLean.") and rank.get(name.split(".")[1], -1) > rank[layer]:
                used.add((module, name))
seen = set()
pending = ["CertiLean"]
while pending:
    name = pending.pop()
    if name in seen:
        continue
    seen.add(name)
    if name not in imports:
        errors.append(f"Unknown library import {name}")
    else:
        pending.extend(imports[name])
errors += [f"CertiLean does not import {name}" for name in sorted(imports.keys() - seen)]
errors += [f"{a} imports {b}, a later layer" for a, b in sorted(used - listed)]
errors += [f"docs/LAYERS.md lists {a} -> {b}, which no import needs" for a, b in sorted(listed - used)]
print("\n".join(errors) or f"layers: {len(order)} layers, {len(used)} listed exceptions, no other import against the order")
sys.exit(bool(errors))
