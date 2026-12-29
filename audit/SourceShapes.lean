module
import Lean
import Std

/-!
# Source signatures in an Init and Std census

Run `CENSUS_TSV=path/to/census.tsv lean audit/SourceShapes.lean` using the toolchain
of the snapshot. Set `CENSUS_CANDIDATES=1` to list the small signatures with a
reported source proof as well. The table's legacy `level3` flag means Lean source
to C. Only green rows enter the comparison, including opaque and unsafe names.

Match exact module and declaration names, including private components. Count
syntactic type heads without unfolding aliases or dropping implicit binders.
Small signatures have at least one argument. Every argument and the result
must be `Bool`, `UInt8`, `UInt16` or `UInt32`.
An unmatched declaration has an unknown signature. A match says nothing about
why a proof is missing, the compiled ABI or eligibility for assembly.
-/

open Lean

meta section

namespace SourceShapes

private abbrev Key := String × String

private def greenRows (path : System.FilePath) : IO (Std.HashMap Key Bool) := do
  let lines ← IO.FS.lines path
  let some first := lines[0]? | throw <| IO.userError "Empty census"
  let header := (first.splitOn "\t").toArray
  let column (field : String) : IO Nat := do
    unless header.count field == 1 do
      throw <| IO.userError s!"Expected one column named {field}"
    return header.idxOf field
  let modCol ← column "module"
  let nameCol ← column "name"
  let statusCol ← column "now"
  let totalCol ← column "level3"
  let mut seen : Std.HashSet Key := {}
  let mut rows : Std.HashMap Key Bool := {}
  for line in lines[1...*], i in [2:lines.size + 1] do
    let fields := (line.splitOn "\t").toArray
    unless fields.size == header.size do
      throw <| IO.userError s!"Wrong number of fields on line {i}"
    let key := (fields[modCol]!, fields[nameCol]!)
    if key.1.isEmpty || key.2.isEmpty || seen.contains key then
      throw <| IO.userError s!"Missing or duplicate module and name on line {i}"
    seen := seen.insert key
    let status := fields[statusCol]!
    if status.isEmpty then throw <| IO.userError s!"Missing status on line {i}"
    let flag := fields[totalCol]!
    unless flag == "" || flag == "1" do
      throw <| IO.userError s!"Unknown level3 flag on line {i}"
    if status == "green" then rows := rows.insert key (flag == "1")
  if rows.isEmpty then throw <| IO.userError "No green rows"
  return rows

private def small (e : Expr) : Bool :=
  [``Bool, ``UInt8, ``UInt16, ``UInt32].any e.consumeMData.isConstOf

private def shape (ty : Expr) (hasArg := false) (allSmall := true) : Name × Bool :=
  match ty with
  | .mdata _ body => shape body hasArg allSmall
  | .forallE _ dom body _ => shape body true (allSmall && small dom)
  | t => (t.getAppFn.constName?.getD .anonymous, hasArg && allSmall && small t)

run_meta do
  let some path ← IO.getEnv "CENSUS_TSV" | throwError "Set CENSUS_TSV to the census.tsv path"
  let listAll := (← IO.getEnv "CENSUS_CANDIDATES") == some "1"
  let mut rows ← greenRows path
  let present := rows.toList.countP Prod.snd
  IO.println s!"Green rows with source proof {present}, without {rows.size - present}"
  let mut heads : Std.HashMap Name Nat := {}
  let mut candidates := #[]
  -- The census includes private compiler helpers, even in transitive imports.
  -- Load their signatures without changing the visibility of this module.
  let env ← Lean.importModules #[{ module := `Lean }, { module := `Std }] {} (level := .private)
  for mod in env.header.moduleNames, data in env.header.moduleData do
    let moduleName := toString mod
    for n in data.constNames do
      let key := (moduleName, toString n)
      let some total := rows[key]? | continue
      let some ci := env.find? n | continue
      rows := rows.erase key
      let (result, isSmall) := shape ci.type
      unless total do heads := heads.insert result (heads.getD result 0 + 1)
      if isSmall then candidates := candidates.push (total, key)
  let unknown := rows.toList.countP Prod.snd
  IO.println s!"Unmatched with source proof {unknown}, without {rows.size - unknown}"
  IO.println "Result heads among matched rows without a source proof"
  for head in [``Option, ``Prod, ``List, ``Array, ``BaseIO, ``ST] do
    IO.println s!"{head}\t{heads.getD head 0}"
  let proved := candidates.countP Prod.fst
  IO.println s!"Small signatures with source proof {proved}, without {candidates.size - proved}"
  for (total, mod, name) in candidates do
    if !total || listAll then
      IO.println s!"{if total then "with" else "without"}\t{mod}\t{name}"

end SourceShapes
