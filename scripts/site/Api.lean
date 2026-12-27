/- Released under Apache 2.0 license as described in the file LICENSE. -/

import Lean

/-!
# API reference data

Read signatures, source ranges, docstrings and direct imports from the compiled environment.
`api.py` prepends the package's imports and supplies its root namespace in `API_ROOT`.
It runs this command separately for libraries with conflicting entry points.
-/

open Lean Meta

namespace Reference

/-- Constructors and projections belong in the public reference alongside their inductives. -/
def kind (env : Environment) (info : ConstantInfo) : String :=
  match info with
  | .ctorInfo _ => "constructor"
  | .inductInfo _ =>
    if isClass env info.name then "class"
    else if isStructure env info.name then "structure"
    else "inductive"
  | .axiomInfo _ => "axiom"
  | .opaqueInfo _ => "opaque"
  | .thmInfo _ => "theorem"
  | .defnInfo _ =>
    if env.isProjectionFn info.name then "field"
    else if isInstanceCore env info.name then "instance"
    else "def"
  | .recInfo _ => "recursor"
  | .quotInfo _ => "quot"

/-- Omit auxiliary declarations produced during elaboration and compilation. -/
def visible (env : Environment) (name : Name) : Bool :=
  !isPrivateName name && !name.hasMacroScopes && !name.isInternalDetail &&
    !isAuxRecursor env name && !isNoConfusion env name && !isRecCore env name &&
    !isMatcherCore env name

/-- Extract a declaration with explicit namespace and source span when available. -/
def declaration (env : Environment) (c : ConstantInfo) : MetaM Json := do
  let name := c.name
  let range := (declRangeExt.find? (level := .server) env name).map (·.range)
  let doc := (← findDocString? env name).getD ""
  let sig ← withOptions (fun opts => opts.setBool `pp.fullNames true |>.setBool `pp.deepTerms true
      |>.set `pp.maxSteps (10000000 : Nat)) do
    return (← PrettyPrinter.ppSignature name).fmt.pretty 90
  return Json.arr #[toJson (kind env c), toJson name.toString, toJson sig, toJson doc,
    toJson (range.map (·.pos.line)), toJson (range.map (·.endPos.line))]

/-- Emit the modules in import order, with declarations in source order. -/
def exportModules (root : Name) (out : IO.FS.Handle) : MetaM Unit := do
  let env ← getEnv
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless root == mod.getRoot do continue
    let docs := ((getModuleDoc? env mod).getD #[]).map (·.doc)
    let imports := data.imports.map (·.module.toString)
    let mut entries := #[]
    for name in data.constNames do
      -- Different modules can generate the same congruence lemma. Use Lean's owner.
      let some idx := env.getModuleIdxFor? name | continue
      unless env.header.moduleNames[idx]! == mod do continue
      unless visible env name do continue
      let some c := env.find? name | continue
      entries := entries.push (← declaration env c)
    out.putStrLn (Json.mkObj [("module", toJson mod.toString), ("docs", toJson docs),
      ("imports", toJson imports), ("entries", toJson entries)]).compress

end Reference

set_option maxHeartbeats 0 in
run_meta do
  let some path ← IO.getEnv "API_OUT" | throwError "Set API_OUT to a JSONL file"
  let out ← IO.FS.Handle.mk path .write
  let some root ← IO.getEnv "API_ROOT" | throwError "Set API_ROOT to the package root"
  Reference.exportModules (.mkSimple root) out
