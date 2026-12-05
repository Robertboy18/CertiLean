#!/usr/bin/env python3
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
"""Bind an imported Lean statement to the Lean theorem that proves it.

`bind_statement.py PROOF STEP THEOREM STATEMENT` reads two NDJSON exports
(lean4export 3.1.0): PROOF, the export of THEOREM alone (its whole proof
closure), and STEP, the export that rocq-lean-import reads.  It checks

  1. THEOREM is a theorem of PROOF whose type is the constant STATEMENT
     itself, without universe arguments;
  2. the closure of STATEMENT (every constant its type and value mention,
     transitively, with inductive types as whole blocks) is the same in PROOF
     and in STEP: the same names, and for each name the same declaration up to
     the numbering of the file, binder names and binder annotations (a hash
     over resolved constant names, levels and expressions, bound variables by
     de Bruijn index; lean4export shares terms up to alpha-equivalence, which
     ignores both, so a binder carries the name and annotation of the first
     occurrence the exporter met);
  3. the axioms PROOF declares are among Lean's three (propext,
     Classical.choice, Quot.sound), and PROOF has no unsafe declaration;
  4. both files come from the same Lean version (the meta line).

So the statement Rocq imports from STEP is, constant for constant, the type of
a theorem the Lean kernel checked, whose proof uses no axiom but Lean's three.
Exit status 0 when all checks pass, 1 otherwise; the summary goes to stdout.

`bind_statement.py --list PAIRS DIR STEP [--digests OUT]` makes the same checks
for every line of PAIRS, one (theorem, statement) pair per line: `THEOREM STATEMENT [MODULE]`, fields
separated by spaces (the format of certify's `<work>/rocq/bind.txt`, whose
third field names the module the caller exports THEOREM from; blank lines and
lines starting with `#` are skipped).  The proof export of THEOREM is
DIR/proof-THEOREM.ndjson; STEP is read once.  It fails at the first pair that
fails, or when PAIRS has no pair or a theorem twice.  With --digests it writes
OUT, one line per pair: `THEOREM sha256 <hex> lines <n> declarations <n>
closure STATEMENT <k> constants digest <16 hex>`, the sha256 of the proof
export's bytes, its line and declaration counts and the closure check's
digest, so a log records which proof export each bound statement was checked
against."""
import hashlib
import json
import os
import sys

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
DECL_KINDS = ("axiom", "def", "thm", "opaque", "quot", "inductive")


def die(msg):
    print("bind: FAILED, " + msg)
    sys.exit(1)


class Export:
    """One NDJSON export, with expressions parsed on demand."""

    def __init__(self, path):
        self.path = path
        self.names = {0: ""}
        self.level_rows = {}
        self.expr_rows = {}
        self.decls = {}      # constant name -> declaration row (inductive blocks shared)
        self.axioms = []
        self.unsafe = []
        self.meta = None
        self.ndecl = 0
        self.lines = 0
        with open(path) as f:
            for row in f:
                self.lines += 1
                if row.startswith('{"in"'):
                    d = json.loads(row)
                    if "str" in d:
                        p, s = self.names[d["str"]["pre"]], d["str"]["str"]
                    else:
                        p, s = self.names[d["num"]["pre"]], str(d["num"]["i"])
                    self.names[d["in"]] = (p + "." + s) if p else s
                elif row.startswith('{"il"'):
                    d = json.loads(row)
                    self.level_rows[d.pop("il")] = d
                elif row.startswith('{"ie":'):
                    self.expr_rows[int(row[6:row.index(",", 6)])] = row
                elif '"ie":' in row:
                    k = row.rindex('"ie":')
                    self.expr_rows[int(row[k + 5:row.index("}", k)])] = row
                elif row.startswith('{"meta"'):
                    self.meta = json.loads(row)["meta"]
                else:
                    self.add_decl(json.loads(row))
        self.level_memo = {}
        self.expr_memo = {}

    def add_decl(self, d):
        (kind, body), = d.items()
        if kind not in DECL_KINDS:
            die("%s: unknown record kind %s" % (self.path, kind))
        self.ndecl += 1
        row = (kind, body)
        if kind == "inductive":
            for t in body["types"]:
                self.decls[self.names[t["name"]]] = row
            for c in body["ctors"]:
                self.decls[self.names[c["name"]]] = row
            for r in body["recs"]:
                self.decls[self.names[r["name"]]] = row
            unsafe = any(x.get("isUnsafe") for part in ("types", "ctors", "recs") for x in body[part])
        else:
            self.decls[self.names[body["name"]]] = row
            unsafe = body.get("isUnsafe") or body.get("safety", "safe") != "safe"
        if kind == "axiom":
            self.axioms.append(self.names[body["name"]])
        if unsafe:
            self.unsafe.append(self.names[body["name"]] if "name" in body else "an inductive block")

    def level(self, i):
        if i == 0:
            return "0"
        if i in self.level_memo:
            return self.level_memo[i]
        (kind, v), = self.level_rows[i].items()
        if kind == "succ":
            s = "s(" + self.level(v) + ")"
        elif kind in ("max", "imax"):
            s = kind + "(" + self.level(v[0]) + "," + self.level(v[1]) + ")"
        elif kind == "param":
            s = "p(" + self.names[v] + ")"
        else:
            die("%s: unknown level kind %s" % (self.path, kind))
        self.level_memo[i] = s
        return s

    def expr_node(self, i):
        d = json.loads(self.expr_rows[i])
        del d["ie"]
        (kind, v), = d.items()
        return kind, v

    @staticmethod
    def children(kind, v):
        if kind in ("app",):
            return [v["fn"], v["arg"]]
        if kind in ("lam", "forallE"):
            return [v["type"], v["body"]]
        if kind == "letE":
            return [v["type"], v["value"], v["body"]]
        if kind == "proj":
            return [v["struct"]]
        if kind == "mdata":
            return [v["expr"]]
        return []

    def canon(self, kind, v):
        """The node with resolved names and levels and child hashes."""
        h = self.expr_memo
        if kind == "bvar":
            return ["bvar", v]
        if kind == "sort":
            return ["sort", self.level(v)]
        if kind == "const":
            return ["const", self.names[v["name"]], [self.level(u) for u in v["us"]]]
        if kind == "app":
            return ["app", h[v["fn"]], h[v["arg"]]]
        if kind in ("lam", "forallE"):
            return [kind, h[v["type"]], h[v["body"]]]
        if kind == "letE":
            return ["letE", v["nondep"], h[v["type"]], h[v["value"]], h[v["body"]]]
        if kind in ("natVal", "strVal"):
            return [kind, v]
        if kind == "proj":
            return ["proj", self.names[v["typeName"]], v["idx"], h[v["struct"]]]
        if kind == "mdata":
            return ["mdata", h[v["expr"]]]
        die("%s: unknown expression kind %s" % (self.path, kind))

    def expr_hash(self, root):
        """Merkle hash of expression `root`, iteratively (terms are deep)."""
        memo = self.expr_memo
        stack = [root]
        while stack:
            i = stack[-1]
            if i in memo:
                stack.pop()
                continue
            kind, v = self.expr_node(i)
            todo = [c for c in self.children(kind, v) if c not in memo]
            if todo:
                stack.extend(todo)
                continue
            stack.pop()
            memo[i] = hashlib.sha256(json.dumps(self.canon(kind, v)).encode()).hexdigest()
        return memo[root]

    def consts_of(self, root, seen, out):
        """Add the constants of expression `root` to `out` (expressions in `seen` are done)."""
        stack = [root]
        while stack:
            i = stack.pop()
            if i in seen:
                continue
            seen.add(i)
            kind, v = self.expr_node(i)
            if kind == "const":
                out.add(self.names[v["name"]])
            stack.extend(self.children(kind, v))

    def decl_exprs(self, kind, body):
        if kind == "inductive":
            for t in body["types"]:
                yield t["type"]
            for c in body["ctors"]:
                yield c["type"]
            for r in body["recs"]:
                yield r["type"]
                for rule in r["rules"]:
                    yield rule["rhs"]
        else:
            yield body["type"]
            if "value" in body:
                yield body["value"]

    def resolve(self, key, v):
        """A declaration field with names and expressions resolved."""
        if key in ("name", "induct", "ctor"):
            return self.names[v]
        if key in ("all", "levelParams") or (key == "ctors" and v and isinstance(v[0], int)):
            return [self.names[x] for x in v]
        if key in ("type", "value", "rhs"):
            return self.expr_hash(v)
        if isinstance(v, list):
            return [self.resolve_obj(x) if isinstance(x, dict) else x for x in v]
        return v

    def resolve_obj(self, d):
        return {k: self.resolve(k, d[k]) for k in sorted(d)}

    def decl_hash(self, kind, body):
        return hashlib.sha256(json.dumps([kind, self.resolve_obj(body)], sort_keys=True).encode()).hexdigest()

    def closure(self, root):
        """name -> declaration hash, over the closure of constant `root`."""
        if root not in self.decls:
            die("%s: %s is not exported" % (self.path, root))
        seen_exprs, blocks, out = set(), {}, {}
        queue, queued = [root], {root}
        while queue:
            n = queue.pop()
            if n not in self.decls:
                die("%s: %s is referenced but not exported" % (self.path, n))
            kind, body = self.decls[n]
            key = id(body)
            if key not in blocks:
                blocks[key] = self.decl_hash(kind, body)
                refs = set()
                for e in self.decl_exprs(kind, body):
                    self.consts_of(e, seen_exprs, refs)
                if kind == "inductive":
                    for part in ("types", "ctors", "recs"):
                        refs.update(self.names[x["name"]] for x in body[part])
                for r in refs - queued:
                    queued.add(r)
                    queue.append(r)
            out[n] = blocks[key]
        return out


def file_sha256(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def bind(proof_path, step, theorem, statement):
    """The checks 1-4 of THEOREM in the export PROOF_PATH against STEP (an Export, or a path read
    on first use); returns the proof export, the closure and its digest."""
    if not os.path.isfile(proof_path):
        die("no proof export %s of %s" % (proof_path, theorem))
    proof = Export(proof_path)
    if theorem not in proof.decls:
        die("%s does not export %s" % (proof_path, theorem))
    kind, body = proof.decls[theorem]
    if kind != "thm":
        die("%s is a %s, not a theorem" % (theorem, kind))
    if body["levelParams"]:
        die("%s has universe parameters" % theorem)
    tkind, tv = proof.expr_node(body["type"])
    if tkind != "const" or proof.names[tv["name"]] != statement or tv["us"]:
        die("the type of %s is not the constant %s" % (theorem, statement))
    bad = sorted(set(proof.axioms) - ALLOWED_AXIOMS)
    if bad:
        die("the proof export declares the axioms %s" % ", ".join(bad))
    if proof.unsafe:
        die("the proof export has unsafe declarations: %s" % ", ".join(proof.unsafe[:5]))
    mine = proof.closure(statement)
    if proof.meta != step().meta:
        die("the exports come from different Lean versions: %s, %s" % (proof.meta, step().meta))
    theirs = step().closure(statement)
    if set(mine) != set(theirs):
        only = sorted(set(mine) ^ set(theirs))
        die("the closures of %s differ in %d names, e.g. %s" % (statement, len(only), ", ".join(only[:5])))
    diff = sorted(n for n in mine if mine[n] != theirs[n])
    if diff:
        die("%d declarations of the closure of %s differ, e.g. %s" % (len(diff), statement, ", ".join(diff[:5])))
    digest = hashlib.sha256("".join("%s %s\n" % (n, mine[n]) for n in sorted(mine)).encode()).hexdigest()
    print("bind: %s : %s; the proof export (%d lines, %d declarations) declares the axioms [%s], no unsafe declaration"
          % (theorem, statement, proof.lines, proof.ndecl, ", ".join(sorted(proof.axioms))))
    print("bind: the closure of %s, %d constants, is identical in both exports (digest %s); 0 declarations differ"
          % (statement, len(mine), digest[:16]))
    return proof, mine, digest


def lazy_export(path):
    cache = []

    def get():
        if not cache:
            cache.append(Export(path))
        return cache[0]
    return get


def read_pairs(path):
    pairs, seen = [], set()
    with open(path) as f:
        for k, row in enumerate(f, 1):
            fields = row.split()
            if not fields or fields[0].startswith("#"):
                continue
            if len(fields) not in (2, 3):
                die("%s:%d: expected THEOREM STATEMENT [MODULE], got %r" % (path, k, row.rstrip("\n")))
            if fields[0] in seen:
                die("%s:%d: %s is listed twice" % (path, k, fields[0]))
            seen.add(fields[0])
            pairs.append((fields[0], fields[1]))
    if not pairs:
        die("%s lists no (theorem, statement) pair" % path)
    return pairs


def main():
    args = sys.argv[1:]
    if args and args[0] == "--list":
        digests = None
        if len(args) == 6 and args[4] == "--digests":
            digests = args[5]
            args = args[:4]
        if len(args) != 4:
            print(__doc__.split("\n\n")[-1])
            sys.exit(2)
        _, pairs_path, directory, step_path = args
        step = lazy_export(step_path)
        rows = []
        for theorem, statement in read_pairs(pairs_path):
            proof_path = "%s/proof-%s.ndjson" % (directory, theorem)
            proof, mine, digest = bind(proof_path, step, theorem, statement)
            rows.append("%s sha256 %s lines %d declarations %d closure %s %d constants digest %s\n"
                        % (theorem, file_sha256(proof_path), proof.lines, proof.ndecl, statement, len(mine),
                           digest[:16]))
        if digests:
            with open(digests, "w") as f:
                f.write("".join(rows))
        print("bind: ok, %d (theorem, statement) pairs of %s" % (len(rows), pairs_path))
        return
    if len(args) != 4:
        print(__doc__.split("\n\n")[1])
        sys.exit(2)
    proof_path, step_path, theorem, statement = args
    bind(proof_path, lazy_export(step_path), theorem, statement)


if __name__ == "__main__":
    main()
