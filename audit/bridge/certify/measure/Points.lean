/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Codegen.Total

/-!
# The points of the generality measure of `certify --bridge`

`lake env lean --run audit/bridge/certify/measure/Points.lean <rows.json>` reads the rows that
`requests.py rows` wrote (module, name, `nameComponents`), imports their modules (with
`LeanCodegen.Tactic.Codegen.Total`), and prints for each row one line
`POINT <module> <request> <point>` (tab-separated), the arguments of one `--bridge <request>
<point>` request of `measure.sh`:

* `<request>` is the name of the constant without its private prefix (`privateToUserName`, the
  name `certify --bridge` matches, `bridgeRefusal?`), printed unescaped, as `String.toName` reads
  it back;
* `<point>` is `<row>:0` for each parameter of its type, comma-separated, when every parameter has
  a `LeanScalar` type (`LeanScalar.ofType?`, with the row `LeanScalar.impureRow`, as
  `Bridge.pointOf` reads it), and `-` otherwise and for a constant without parameters; certify
  then refuses a request whose function has a parameter of another type, with its reason.

A row whose constant the imported environment lacks is printed with the point `?`, and the exit
code is then 1, so that no row is skipped silently.
-/

open Lean Meta LeanCodegen.Tactic.Codegen LeanCodegen.EndToEnd

/-- The prefix of a row in a `--bridge` literal (`Bridge.rowOf?` reads it back). -/
def rowText : ScalarRow → String
  | .uint8 => "uint8" | .uint16 => "uint16" | .uint32 => "uint32" | .uint64 => "uint64"
  | .usize => "usize"

/-- The point of the constant `name`: `<row>:0` per parameter, or `-` (module docstring). -/
def pointText (name : Name) : MetaM String := do
  let info ← getConstInfo name
  let levels := info.levelParams.map fun _ => Level.zero
  let rows ← forallTelescope (info.instantiateTypeLevelParams levels) fun parameters _ =>
    parameters.toList.mapM fun parameter => do
      return (← LeanScalar.ofType? (← inferType parameter)).map fun scalar =>
        rowText scalar.impureRow ++ ":0"
  if rows.isEmpty || rows.any (·.isNone) then return "-"
  return ",".intercalate (rows.filterMap id)

/-- The name of the components `nameComponents` of a JSON report. -/
def nameOf (components : Array Json) : Except String Name :=
  components.foldlM (init := .anonymous) fun name component =>
    match component with
    | .str s => pure (.str name s)
    | .num n => match n.mantissa.toNat? with
      | some k => if n.exponent == 0 then pure (.num name k) else throw s!"component {n}"
      | none => throw s!"component {n}"
    | other => throw s!"component {other}"

unsafe def main (args : List String) : IO UInt32 := do
  let [file] := args | IO.eprintln "usage: lean --run Points.lean <rows.json>"; return 2
  let json ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
  let rows ← IO.ofExcept (json.getObjValAs? (Array Json) "rows")
  let modules ← rows.foldlM (init := #[]) fun modules row => do
    let module := (← IO.ofExcept (row.getObjValAs? String "module")).toName
    return if modules.contains module then modules else modules.push module
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules ((#[`LeanCodegen.Tactic.Codegen.Total] ++ modules).map
    fun module => ({ module } : Import)) {} (loadExts := true) (leakEnv := true)
  let mut missing := 0
  for row in rows do
    let module ← IO.ofExcept (row.getObjValAs? String "module")
    let name ← IO.ofExcept (nameOf (← IO.ofExcept (row.getObjValAs? (Array Json) "nameComponents")))
    let request := (privateToUserName name).toString (escape := false)
    if !env.contains name then
      IO.println s!"POINT\t{module}\t{request}\t?"
      missing := missing + 1
      continue
    let (text, _) ← ((pointText name).run' {} {}).toIO
      { fileName := "<Points>", fileMap := default, maxHeartbeats := 0 } { env }
    IO.println s!"POINT\t{module}\t{request}\t{text}"
  if missing > 0 then
    IO.eprintln s!"points: {missing} rows name no constant of the imported environment"
  return if missing > 0 then 1 else 0
