import Lean

/-!
# Theorems of certificates that a new build lost

`lean --run scripts/Lost.lean OLD NEW [MODULE ...]` compares the certificates in the object files of two builds of this
repository. `OLD` and `NEW` are their directories `.lake/build/lib/lean`. For each `MODULE`, or for each module that
`OLD` has a file of, it prints the declarations below a name `certified` that only `OLD` has (`LOST`) and those that only
`NEW` has (`NEW`).

A step of certify that fails costs a claim and no error of the build, so this is a check for a change to certify. It
reads the files without their imports. It exits with status 1 when a declaration is lost or `NEW` has no file of the
module.
-/

open Lean

/-- The declarations below a name `certified` in the object file `file`. -/
def certificates (file : System.FilePath) : IO NameSet := do
  let (data, _) ← readModuleData file
  return data.constNames.foldl (init := {}) fun names name =>
    if name.components.contains `certified && !name.isInternalDetail then names.insert name else names

/-- The modules with an object file below `directory`, whose modules start with `parent`. -/
partial def modules (directory : System.FilePath) (parent : Name := .anonymous) : IO (Array Name) := do
  let mut found := #[]
  for entry in ← directory.readDir do
    if ← entry.path.isDir then found := found ++ (← modules entry.path (parent.str entry.fileName))
    else if entry.path.extension == some "olean" then found := found.push (parent.str (entry.path.fileStem.getD ""))
  return found.qsort Name.lt

/-- Prints the differences and says whether nothing is lost. -/
def main (arguments : List String) : IO UInt32 := do
  let old :: new :: named := arguments
    | throw (IO.userError "lean --run scripts/Lost.lean OLD NEW [MODULE ...]")
  let mut (compared, lost, missing) := (0, 0, 0)
  let targets ← if named.isEmpty then modules old else pure (named.map String.toName).toArray
  for module in targets do
    let before ← certificates (modToFilePath old module "olean")
    if before.isEmpty then continue
    compared := compared + 1
    let file := modToFilePath new module "olean"
    unless ← file.pathExists do
      IO.println s!"MISSING {module}"
      missing := missing + 1
      continue
    let after ← certificates file
    for name in before do
      unless after.contains name do
        IO.println s!"LOST {module} {name}"
        lost := lost + 1
    for name in after do
      unless before.contains name do IO.println s!"NEW {module} {name}"
  IO.println s!"{compared} modules with certificates, {lost} declarations lost, {missing} modules missing"
  return if lost + missing == 0 then 0 else 1
