"""Plan import-closed batches and convert plain Lean headers. Default is read-only.

Run from the repository root. Use --pilot 100 to select a bottom-up pilot,
--next 200 to select a later batch, or --paths FILE to check a handover's
explicit file list. Inspect the plan before repeating with --write.
"""
import argparse
import re
from pathlib import Path

IMPORT = re.compile(r"(?:(?:public|meta)\s+)*import\s+(?P<mods>.+)")
IDENT = re.compile(r"[\w']+(?:\.[\w']+)*")
ROOTS = ("CertiLean", "CertiLeanCertify", "CertiLeanExamples", "CertiLeanTest")


# Elaboration-only modules in the pilot. Keep ordinary code in the default section.
META_SECTIONS = {
    "Base/FieldInversions",
    "Base/KernelBlockers",
    "Base/KernelForm",
    "Base/ListEntries",
    "Base/LoweringCases",
    "Contract/Rows/Generate/Float",
    "Contract/Rows/Generate/FloatModel",
    "Contract/Rows/Generate/FloatRows",
    "Impure/CaseSelections",
    "Source/Record",
    "Runtime/Rows/Generate",
    "Runtime/Rows/Generate/Signed",
}

# Explicit imports for tactics, generated code and reductions that plain Lean
# files obtained transitively. "import all" affects only the private environment.
IMPORTS = {
    "Runtime/Model": ("import all Lean.Compiler.LCNF.Basic",),
    "Runtime/Literal": ("public import Lean.Runtime",),
    "Runtime/SetGuard": ("import all Lean.Compiler.LCNF.Basic",),
    "Runtime/RefCount/RunKeeps": ("import all Lean.Compiler.LCNF.Basic",),
    "Source/Record": (
        "public meta import Lean",
        "public meta import CertiLean.Quote.LCNF",
    ),
    "EndToEnd/Certify/CodeName": ("public import Lean.Compiler.ExternAttr",),
    "Runtime/Ownership/SelectAlt": ("import all Lean.Compiler.LCNF.Basic",),
    "Source/ReferenceEffects": ("import all Lean.Compiler.LCNF.Basic",),
    "Source/WP": ("import all Lean.Compiler.LCNF.Basic",),
    "Tactic/Coverage": ("public import Lean.Compiler.LCNF.Basic",),
    "Base/Attributes": (
        "public meta import Lean.LabelAttribute",
        "public meta import Lean.Meta.Tactic.Simp.RegisterCommand",
    ),
    "Base/FieldInversions": (
        "public meta import Lean.Elab.Command",
        "public meta import Lean.Meta.Tactic.Assumption",
        "public meta import Lean.Meta.Tactic.Cases",
    ),
    "Base/KernelBlockers": (
        "public meta import CertiLean.Base.Attributes",
        "public meta import Lean.Elab.Command",
    ),
    "Base/KernelForm": (
        "public meta import Lean",
    ),
    "Base/ListEntries": (
        "public meta import Lean.Elab.Tactic.BuiltinTactic",
    ),
    "Base/LoweringCases": (
        "public import Lean.Meta.Tactic.Cases",
        "public import Lean.Meta.Tactic.Subst",
        "public meta import Lean.Elab.Tactic.ElabTerm",
        "public meta import Lean.Meta.Tactic.Cases",
        "public meta import Lean.Meta.Tactic.Subst",
    ),
    "Base/Utf8Of": (
        "public meta import Lean.Elab.SyntheticMVars",
        "public meta import Lean.Meta.Eval",
    ),
    "EmitC/Mangle": (
        "public import Lean.Compiler.NameMangling",
        "import all Lean.Compiler.NameMangling",
        "public meta import Lean.Elab.Command",
        "public meta import Lean.Meta.Eqns",
        "import all Init.Data.Repr",
    ),
    "EmitC/NameBytes": (
        "import all Init.Prelude",
        "import all Init.Meta.Defs",
        "import all Init.Data.ToString.Name",
        "import all Lean.Data.Name",
        "import all Lean.Expr",
        "import all Lean.Compiler.LCNF.Types",
    ),
    "EmitC/NumberTrie": (
        "public import Lean.ToExpr",
    ),
    "EmitC/Upstream": (
        "public meta import Lean.Elab.Command",
        "import all Lean.Compiler.LCNF.EmitC",
    ),
    "Impure/CaseSelections": (
        "public meta import Lean.Elab.Command",
        "public meta import Lean.Meta.Tactic.Apply",
        "public meta import Lean.Meta.Tactic.Assumption",
        "public meta import Lean.Meta.Tactic.Cases",
    ),
    "Impure/Direct/SupportedType": (
        "public meta import Lean.Elab.Tactic.ElabTerm",
        "public meta import Lean.Elab.Tactic.Location",
        "public import Lean.Compiler.LCNF.Basic",
    ),
    "Impure/Semantics": (
        "public import Lean.Compiler.LCNF.Basic",
        "import all Lean.Expr",
        "import all Lean.Compiler.LCNF.Basic",
    ),
    "Runtime/Rows/Generate": (
        "public meta import Lean",
    ),
}


def header(path):
    """Locate complete import lines without reading text inside comments as Lean."""
    text = path.read_bytes().decode()
    lines = text.splitlines(keepends=True)
    depth, imports, problems = 0, {}, []
    existing = False
    first = None
    for n, line in enumerate(lines):
        if not depth and first is None and line.lstrip().startswith(("/-!", "/--")):
            first = n
        pos, code = 0, ""
        while pos < len(line):
            pair = line[pos:pos+2]
            if depth:
                if pair == "/-":
                    depth += 1
                elif pair == "-/":
                    depth -= 1
                else:
                    pos += 1
                    continue
                pos += 2
            elif pair == "--":
                break
            elif pair == "/-":
                depth += 1
                code += " "
                pos += 2
            else:
                code += line[pos]
                pos += 1
        code = code.strip()
        if not code:
            continue
        if code == "module" and not imports:
            existing = True
            continue
        if first is None:
            first = n
        m = IMPORT.fullmatch(code)
        if not m:
            if code == "prelude":
                problems.append("prelude needs manual ordering")
                continue
            break
        mods = m["mods"].split()
        if mods[0] == "all":
            if not existing:
                problems.append("import all needs a visibility review")
            mods = mods[1:]
        if not mods or not all(IDENT.fullmatch(k) for k in mods):
            problems.append(f"inspect import on line {n+1}")
        if depth or (not existing and not line.lstrip().startswith(("import ", "meta import "))):
            problems.append(f"inspect import layout on line {n+1}")
        imports[n] = mods
    deps = {k for mods in imports.values() for k in mods}
    if not existing and not imports and first is None:
        problems.append("no ordinary import header")
    if existing or problems:
        return existing, deps, text, problems
    nl = "\r\n" if "\r\n" in text else "\n"
    key = path.with_suffix("").as_posix().removeprefix("CertiLean/")
    section = "@[expose] public " + ("meta " if key in META_SECTIONS else "") + "section"
    extra = [line for line in IMPORTS.get(key, ()) if line not in text.splitlines()]
    if not imports:
        lines.insert(first, nl.join(["module", *extra, "", section, "", ""]))
        return False, deps, "".join(lines), []
    for n in imports:
        lines[n] = re.sub(r"^(\s*)", r"\1public ", lines[n], count=1)
    lines[min(imports)] = "module" + nl + lines[min(imports)]
    last = max(imports)
    lines[last] = nl.join([lines[last].rstrip("\r\n"), *extra, "", section, ""])
    return False, deps, "".join(lines), []


def library():
    for name in ROOTS:
        root = Path("tests") if name == "CertiLeanTest" else Path(".")
        folder = root / name
        if folder.with_suffix(".lean").is_file():
            yield name, folder.with_suffix(".lean")
        for path in sorted(folder.rglob("*.lean")):
            yield ".".join(path.relative_to(root).with_suffix("").parts), path


def main():
    p = argparse.ArgumentParser(description=__doc__)
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--pilot", type=int)
    mode.add_argument("--next", type=int)
    mode.add_argument("--paths", type=Path)
    p.add_argument("--write", action="store_true")
    a = p.parse_args()
    files = dict(library())
    if "CertiLean" not in files:
        p.error("run at the project root")
    meta = {k: header(path) for k, path in files.items()}
    converted = {k for k in meta if meta[k][0]}
    if a.paths:
        lookup = {path: k for k, path in files.items()}
        names = {Path(l) for l in a.paths.read_text().splitlines() if l}
        if names - lookup.keys():
            p.error(f"unknown files {sorted(names - lookup.keys())}")
        chosen = {lookup[n] for n in names} - converted
        limit = len(chosen)
    else:
        limit = a.pilot if a.pilot is not None else a.next
        if limit < 1:
            p.error("batch size must be positive")
        chosen = {n for n in files if n.split('.')[0] == "CertiLean"} - converted
    if a.pilot:
        # Prefer foundations and their own prerequisites, before unrelated leaves.
        pool = {k for k in chosen if k.startswith(("CertiLean.Base.", "CertiLean.CompCert.V318."))}
        stack = list(pool)
        while stack:
            for name in (meta[stack.pop()][1] & chosen) - pool:
                pool.add(name)
                stack.append(name)
        if len(pool) >= limit:
            chosen = pool
    order = []
    def priority(k):
        return (not k.startswith(("CertiLean.Base.", "CertiLean.CompCert.V318.")), k)
    while chosen and len(order) < limit:
        ready = sorted((k for k in chosen if meta[k][1].intersection(files) <= converted), key=priority)
        if not ready:
            blocked = {k: sorted(meta[k][1].intersection(files) - converted) for k in sorted(chosen)[:8]}
            p.error(f"unconverted imports or cycle {blocked}")
        for k in ready[:limit-len(order)]:
            chosen.remove(k)
            order.append(k)
            converted.add(k)
    problems = []
    for k in order:
        path = files[k]
        if path.is_symlink() or not path.resolve().is_relative_to(Path.cwd().resolve()):
            p.error(f"check path {path}")
        problems.extend(f"{path} — {msg}" for msg in meta[k][3])
        print(path)
    if problems:
        p.error("\n".join(problems))
    if a.write:
        for k in order:
            files[k].write_bytes(meta[k][2].encode())


if __name__ == "__main__":
    main()
