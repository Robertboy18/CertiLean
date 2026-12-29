module

public import Lean.Data.Json
import Std.Data.HashMap

/-!
# Compare a new certification run with a saved module report

Compare reported evidence by structured Lean name. A green function can lose
its source theorem, gain a premise or change its input domain. These are review
signals. Equality of report fields does not establish semantic equivalence.
-/

open Lean
namespace CertiLeanCertify.Baseline

/-- One complete, unambiguous module report. -/
public structure Snapshot where
  header : Json
  entries : Std.HashMap String Json

private def green (row : Json) := row.getObjValD "status" == .str "certified"

private def items (row : Json) (field : String) : Array Json :=
  ((row.getObjValD field).getArr?).toOption.getD #[]

/-- Reject partial data and malformed identities rather than treating them as
an empty baseline. Name components distinguish a literal dot from a namespace. -/
public def read (moduleName : String) (report : Json) : Except String Snapshot := do
  let name ← report.getObjValAs? String "module"
  unless name == moduleName do throw s!"expected module {moduleName}, got {name}"
  for key in ["shard", "missing", "selection"] do
    if report.getObjVal? key |>.isOk then throw s!"need a full module report (found {key})"
  let schema := report.getObjValD "statementSchema"
  unless schema == .null || schema == toJson 1 do throw "unsupported statement schema"
  let rows ← (← report.getObjVal? "functions").getArr?
  let _ ← (← report.getObjVal? "trustPolicy").getObjValAs? (Array String) "extra"
  let mut entries : Std.HashMap String Json := {}
  let mut count := 0
  for row in rows do
    let label ← row.getObjValAs? String "name"
    let parts ← (← row.getObjVal? "nameComponents").getArr?
    if parts.isEmpty || parts.any (fun x => !x.getStr?.isOk && !x.getNat?.isOk) then
      throw s!"invalid name components for {label}"
    let key := (Json.arr parts).compress
    if entries.contains key then throw s!"duplicate function {label}"
    entries := entries.insert key row
    if green row then
      count := count + 1
      if schema != .null then
        let _ ← (← row.getObjVal? "statements").getArr?
      let _ ← row.getObjValAs? (Array String) "theorems"
      let _ ← row.getObjValAs? (Array String) "axioms"
      let _ ← row.getObjValAs? (Option String) "total"
    else unless (← row.getObjValAs? String "status") == "not certified" do
      throw s!"unknown status for {label}"
  unless count == (← report.getObjValAs? Nat "certified") &&
      rows.size - count == (← report.getObjValAs? Nat "notCertified") do
    throw "report counts disagree with function statuses"
  return ⟨report, entries⟩

/-- Check a full-module baseline before loading the compiler. -/
public def load (moduleName path : String) : IO Snapshot := do
  let text ← IO.FS.readFile path
  IO.ofExcept (Json.parse text >>= read moduleName)

private def reason (row : Json) (key : String) : String :=
  match row.getObjValAs? String key with
  | .ok msg => " — " ++ (((msg.splitOn "\n").headD "").take 240).toString
  | .error _ => ""

/-- Compare a single pair. New evidence is allowed. Changed scopes and
unmatched old claims require review even if both verdicts remain green. -/
private def changes (old now : Json) : Array String := Id.run do
  if !green now then
    return if green old then #["lost certificate" ++ reason now "reason"] else #[]
  if !green old then return #[]
  let mut out := #[]
  if old.getObjValD "total" != .null && now.getObjValD "total" == .null then
    out := out.push ("lost source → C proof" ++ reason now "totalReason")
  for key in ["theorems", "listedClaims", "statements"] do
    let current := items now key
    for t in items old key do
      unless current.contains t do
        let label := t.getStr?.toOption <|> (t.getObjValAs? String "theorem").toOption <|>
          (t.getObjVal? "theorem").toOption.map (·.compress)
        out := out.push s!"lost or changed {key} entry {label.getD ""}"
        break
  for key in ["axioms", "premises", "assumptions", "otherAssumptions", "otherMemoryPremises",
              "argumentDomains", "domains", "externs", "initializerExterns", "coldPathExterns",
              "otherModuleCalls", "csimp"] do
    let previous := items old key
    for x in items now key do
      unless previous.contains x do
        out := out.push s!"new {key} entry {(x.getStr?.toOption.getD x.compress).take 160}"
        break
  for key in ["level1Scope", "level3Scope", "warmScope", "reachedScope", "returnsValue",
              "warmTotal", "initialClaim", "coldClaim", "reachedInitialClaim", "headerRow"] do
    if old.getObjValD key != .null && old.getObjValD key != now.getObjValD key then
      if key != "level3Scope" || now.getObjValD "total" != .null then
        out := out.push s!"changed {if key == "level3Scope" then "source → C scope" else key}"
  -- A theorem can refer to the function by name even when its body changes.
  -- The recording may include callees, so report the change without assigning blame.
  if old.getObjValD "cDigest" != .null && old.getObjValD "cDigest" != now.getObjValD "cDigest" then
    out := out.push (if now.getObjValD "cDigest" == .null then "lost C recording digest"
      else "changed C recording")
  if old.getObjValD "certificate" != now.getObjValD "certificate" then
    out := out.push "changed certificate kind"
  return out

/-- Stable diagnostics for CI. New rejections are reported separately from
existing failures. Reordering rows or changing elapsed time has no effect. -/
public def compare (old now : Snapshot) : Array String := Id.run do
  let mut out := #[]
  for key in ["worldPremises", "worldDomains"] do
    if old.header.getObjValD key != now.header.getObjValD key then
      out := out.push s!"changed {key}"
  let before := items (old.header.getObjValD "trustPolicy") "extra"
  for x in items (now.header.getObjValD "trustPolicy") "extra" do
    unless before.contains x do out := out.push s!"new trust dependency {x.compress}"
  for (key, row) in old.entries do
    let name := (row.getObjValAs? String "name").toOption.getD key
    match now.entries[key]? with
    | none => if green row then out := out.push s!"{name} — certified function missing"
    | some current =>
      for msg in changes row current do out := out.push s!"{name} — {msg}"
  for (key, row) in now.entries do
    if !old.entries.contains key && !green row then
      let name := (row.getObjValAs? String "name").toOption.getD key
      out := out.push s!"{name} — new rejection{reason row "reason"}"
  return out.qsort (· < ·)

end CertiLeanCertify.Baseline
