#!/usr/bin/env python3
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
"""The part of a Lean proof export that an import on top of the statement import still declares.

`delta.py PROOF STEP THEOREM STATEMENT OUT` reads PROOF, the NDJSON export (lean4export 3.1.0) of
the Lean theorem THEOREM alone (its whole proof closure), and STEP, the export that
../rocq/ImportStep.v imports (Bridge.ImportStep), and writes OUT, the import of THEOREM on top of
Bridge.ImportStep (rocq-lean-import keeps the constants it declared across a Require, the
LEAN-IMPORT-STATE object of its src/lean.ml, so a constant of STEP is named, not declared again):

  1. the checks of ../scripts/bind_statement.py: THEOREM is a theorem of PROOF whose type is the
     constant STATEMENT, the closure of STATEMENT is the same declaration for declaration in PROOF
     and in STEP, PROOF declares no axiom but Lean's three and no unsafe declaration, and both
     come from the same Lean version;
  2. every declaration of PROOF that declares a name STEP declares (an inductive block as a whole)
     is the same declaration in both (bind_statement.py's hash: names, levels and expressions
     resolved, binder names ignored) and is left out of OUT; a block of which STEP declares only
     some names, or a declaration that differs, fails the script;
  3. OUT is PROOF's lines in PROOF's order without those declarations: the meta line and every
     name, level and expression line (each NDJSON file of the plugin starts with an empty table)
     and the other declarations, THEOREM among them.

`delta.py --over PROOF OUT STEP...` (two libraries imported on top of a common one and
Required together) does 2 and 3 against several exports and no step 1 (no theorem is bound;
every STEP must come from PROOF's Lean version): a declaration is left out when the first STEP that
declares one of its names declares the whole block, the same.

It prints `delta: <k> of <n> declarations kept (<d> declared by STEP, identical), <l> lines` and
exits 0, or prints `delta: FAILED, ...` and exits 1.  Python only; no Lean or Rocq runs here."""
import json
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "scripts"))
import bind_statement  # noqa: E402


def die(msg):
    print("delta: FAILED, " + msg)
    sys.exit(1)


def block_names(proof, kind, body):
    if kind == "inductive":
        return [proof.names[x["name"]] for part in ("types", "ctors", "recs") for x in body[part]]
    return [proof.names[body["name"]]]


def split(proof, steps):
    """The ids of the declaration rows of PROOF that no export of STEPS declares, the number of
    rows that one does (identical: else the script fails) and the number of rows."""
    keep, dropped, total = set(), 0, 0
    seen = set()
    for name, (kind, body) in proof.decls.items():
        if id(body) in seen:
            continue
        seen.add(id(body))
        total += 1
        names = block_names(proof, kind, body)
        step = next((st for st in steps if any(n in st.decls for n in names)), None)
        if step is None:
            keep.add(id(body))
            continue
        known = [n for n in names if n in step.decls]
        if len(known) != len(names):
            die("STEP declares %d of the %d names of the block of %s (e.g. %s, not %s)"
                % (len(known), len(names), names[0], known[0], sorted(set(names) - set(known))[0]))
        skind, sbody = step.decls[names[0]]
        if skind != kind or step.decl_hash(skind, sbody) != proof.decl_hash(kind, body):
            die("%s is declared otherwise in STEP than in PROOF" % names[0])
        dropped += 1
    return keep, dropped, total


def write(proof_path, proof, keep, out):
    """Writes OUT (step 3); returns its numbers of declarations and of lines."""
    # The same classification of the lines as bind_statement.Export: a name, a level, an
    # expression (its "ie" key first or not) or the meta line is copied; any other line is a
    # declaration, copied when kept.
    lines = kept = 0
    with open(proof_path) as f, open(out, "w") as g:
        for row in f:
            if not (row.startswith('{"in"') or row.startswith('{"il"') or row.startswith('{"ie":')
                    or '"ie":' in row or row.startswith('{"meta"')):
                (kind, body), = json.loads(row).items()
                if id(proof.decls[block_names(proof, kind, body)[0]][1]) not in keep:
                    continue
                kept += 1
            g.write(row)
            lines += 1
    if kept != len(keep):
        die("wrote %d declarations, expected %d" % (kept, len(keep)))
    return kept, lines


def main():
    if len(sys.argv) >= 5 and sys.argv[1] == "--over":
        proof_path, out = sys.argv[2:4]
        proof = bind_statement.Export(proof_path)
        steps = [bind_statement.Export(p) for p in sys.argv[4:]]
        for st in steps:
            if st.meta != proof.meta:
                die("%s and %s come from different Lean versions" % (proof_path, st.path))
        keep, dropped, total = split(proof, steps)
        kept, lines = write(proof_path, proof, keep, out)
        print("delta: %d of %d declarations kept (%d declared by the %d STEP exports, identical), %d lines"
              % (kept, total, dropped, len(steps), lines))
        return
    if len(sys.argv) != 6:
        print(__doc__.split("\n\n")[1])
        print(__doc__.split("\n\n")[3])
        sys.exit(2)
    proof_path, step_path, theorem, statement, out = sys.argv[1:]
    step_export = bind_statement.lazy_export(step_path)
    proof, _, digest = bind_statement.bind(proof_path, step_export, theorem, statement)
    keep, dropped, total = split(proof, [step_export()])
    if id(proof.decls[theorem][1]) not in keep:
        die("STEP declares %s itself" % theorem)
    kept, lines = write(proof_path, proof, keep, out)
    print("delta: %d of %d declarations kept (%d declared by STEP, identical; the closure of %s digest %s), %d lines"
          % (kept, total, dropped, statement, digest[:16], lines))

if __name__ == "__main__":
    main()
