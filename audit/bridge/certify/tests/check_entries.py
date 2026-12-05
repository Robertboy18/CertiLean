#!/usr/bin/env python3
# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Authors: Robert Joseph George
"""The check of audit/bridge/certify/entries.txt, the input of audit/bridge/frontend/c5.sh, after
`audit/bridge/certify/run.sh all` with the default requests.

One line per default request of run.sh, in its order, of five fields separated by one space:
`<Module> <function> <Lean Entry constant> <ENTRY C expression> <expected int>`. The constant is
`BridgeCertifyEntry.<name>`, a `noncomputable def <name> : BridgeGeneralEntry.Entry` of the
generated build/bridge/certify/entries/BridgeCertifyEntries.lean with its theorem
`<name>_runs : <name>.Runs`; the C expression (no space) and the int are those of the line
`bridge <function>: entry <C expression> <int>: ...` of the module's certify log, and the file is
the entries.txt that the run generated. Exit 1 with the first difference.
"""

import pathlib
import re
import sys

root = pathlib.Path(__file__).resolve().parents[4]
work = root / "build/bridge/certify"


def tag(module):
    return re.sub(r"[^A-Za-z0-9]", lambda m: "_%x_" % ord(m.group()), module)


def defaults():
    """The default requests of run.sh: the triples of its `set --` block."""
    text = (root / "audit/bridge/certify/run.sh").read_text()
    block = re.search(r"\n  set -- (.*?)\n  defaults=1\n", text, re.S)
    if not block:
        sys.exit("run.sh: no default requests")
    words = block.group(1).replace("\\\n", " ").split()
    return [tuple(words[i:i + 3]) for i in range(0, len(words), 3)]


def main():
    published = root / "audit/bridge/certify/entries.txt"
    lines = published.read_text().splitlines()
    requests = defaults()
    if len(lines) != len(requests):
        sys.exit(f"{published}: {len(lines)} lines, run.sh has {len(requests)} default requests")
    generated = work / "entries.txt"
    if not generated.exists() or generated.read_text() != published.read_text():
        sys.exit(f"{published} is not the {generated} of the last run.sh all")
    lean = (work / "entries/BridgeCertifyEntries.lean").read_text()
    for line, (module, function, _) in zip(lines, requests):
        fields = line.split(" ")
        if len(fields) != 5 or not all(fields):
            sys.exit(f"{published}: not five fields separated by one space: {line!r}")
        name_module, name_function, constant, expression, integer = fields
        if (name_module, name_function) != (module, function):
            sys.exit(f"{published}: {line!r} is not the request {module} {function} of run.sh")
        if not re.fullmatch(r"-?[0-9]+", integer) or not -2 ** 31 <= int(integer) < 2 ** 31:
            sys.exit(f"{published}: {integer} is not a 32-bit int")
        prefix = "BridgeCertifyEntry."
        name = constant[len(prefix):]
        if not constant.startswith(prefix) or not re.fullmatch(r"Certify[0-9]+_[A-Za-z0-9_]+", name):
            sys.exit(f"{published}: {constant} is not a BridgeCertifyEntry constant")
        for declaration in (f"\nnoncomputable def {name} : BridgeGeneralEntry.Entry :=\n",
                            f"\ndef {name}_Runs : Prop := {name}.Runs\n",
                            f"\ntheorem {name}_runs : {name}_Runs :=\n"):
            if declaration not in lean:
                sys.exit(f"BridgeCertifyEntries.lean has no {declaration.strip()}")
        log = (work / "log" / f"certify-{tag(module)}.log").read_text()
        if f"\nbridge {function}: entry {expression} {integer}: " not in "\n" + log:
            sys.exit(f"certify-{tag(module)}.log has no line bridge {function}: entry {expression} {integer}")
    print(f"entries.txt: {len(lines)} entries, each a request of run.sh, a BridgeCertifyEntry "
          "constant with its statement _Runs, its _runs theorem and the entry line of its certify log")


if __name__ == "__main__":
    main()
