/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanTest.Certify.ByteArrayRoute
import CertiLeanTest.Certify.ExactQuotient
import CertiLeanTest.Certify.IP
import CertiLeanTest.Certify.NumberRoute
import CertiLeanTest.Certify.ScalarArray
import CertiLeanTest.Certify.TableModule
import CertiLeanCertify.Report

/-!
# The plain and the JSON report state the same claim

For every claim through a runtime table in the imported tests, the lines of the plain report
(`Entry.claimText`) and the fields of the JSON report (`Entry.json`) have the same premises, domains,
assumptions and runtime scope, and the scope is not empty. The domains are those of the source steps
of the table that the claim names (`claimDomains`): the bound `2 ^ 64` of `Int.trailingZeros` in
`NumberRoute.count`, and `n < UInt64.size` in `NumberRoute.bounded`.
-/

namespace CertiLeanTest.Certify.ReportAgreement

open Lean Meta CertiLeanCertify

/-- The row that certify reports of the claim `refines` of a function that calls `externs`. -/
def entryOf (refines : Name) (externs : Array Name) : MetaM Entry := do
  let env ← getEnv
  let selected := claimTheorem env refines
  let (premises?, scope) := claimReport env selected
  let domains ← claimDomains refines externs
  let certified : CertiLean.Tactic.Certify.Certified :=
    { fragment := "array", refines, returns? := none, axioms := #[], kernelHeartbeats := #[] }
  return {
    name := refines.getPrefix.getPrefix
    externs := #[]
    others := #[]
    verdict := .certified certified
    premises := premises?.getD #[]
    classified := premises?.isSome
    assumptions := claimAssumptions env [selected]
    domains
    level1Scope := scope }

/-- Whether the plain report of `plain` and the JSON report of `json` state the same premises,
domains, assumptions and scope. -/
def agree (plain json : Entry) : Bool :=
  let lines (label : String) := plain.claimText.filterMap fun line =>
    (line.dropPrefix? s!"  {label}: ").map (·.toString)
  let fields (field : String) : Array String := match (json.json false).getObjVal? field with
    | .ok (.str text) => #[text]
    | .ok value => (fromJson? value).toOption.getD #["not a list of texts"]
    | .error _ => #[]
  [("premise", "premises"), ("domain", "domains"), ("assumption", "assumptions"),
    ("scope", "level1Scope")].all fun (label, field) => lines label == fields field

/-- The tables (`CallTable`) that the environment defines. -/
def tableNames (env : Environment) : Array Name :=
  env.constants.map₁.fold (init := #[]) fun tables name info =>
    if info.type.isAppOf ``CertiLean.Source.Model.CallTable && info.isDefinition then
      tables.push name else tables

/-- The names of the operations of the table `table`. -/
def operationNames (table : Name) : MetaM (Array Name) := do
  let tableE := mkConst table
  (← closedValues (← inferType tableE).appArg!).mapM fun operation => do
    reduceEval (← mkAppM ``CertiLean.Source.Model.CallTable.name #[tableE, operation])

run_meta do
  let env ← getEnv
  let tables := tableNames env
  let names ← tables.flatMapM operationNames
  -- Each operation of each table states a domain: at least the shape of its arguments.
  for table in tables do
    let names ← operationNames table
    let domains ← tableDomains #[table] names
    -- Layouts without extra calls use a table indexed by Empty. Only this
    -- type can have no names, and it must produce no domains in the report.
    let empty := (← inferType (mkConst table)).appArg!.isConstOf ``Empty
    unless names.isEmpty == empty && domains.size == names.size do
      throwError "{table}: {domains.size} domains of {names.size} operations"
  let claims := env.constants.map₁.fold (init := #[]) fun claims name info =>
    let body := info.type.consumeMData.getForallBody.consumeMData
    if name matches .str (.str _ "certified") "refines" && (body.getAppFn.constName?.bind
        (tableClaim? env · body.getAppArgs "")).isSome then claims.push name else claims
  -- The claims of the imported tests: every family of tables has some.
  unless claims.size ≥ 20 do throwError "only {claims.size} claims through a table"
  for claim in claims do
    let entry ← entryOf claim names
    if entry.level1Scope.isEmpty || !entry.classified then throwError "{claim} states no scope"
    if entry.domains.isEmpty then throwError "{claim} states no domain"
    unless agree entry entry do throwError "the reports of {claim} differ"
    -- A report that leaves out or changes one text does not agree with the other.
    for other in [{ entry with level1Scope := "" }, { entry with domains := entry.domains.pop },
        { entry with premises := entry.premises.push "CountsReady entry" },
        { entry with assumptions := entry.assumptions.push `assumption }] do
      if agree other entry || agree entry other then
        throwError "the reports of {claim} agree with a changed one"

/--
info: #["Int.trailingZeros: arguments = [v] ∧ CertiLean.Source.Model.IntRep state i v ∧ i.trailingZeros < 2 ^ 64 ∧ ∃ after result,\n  CertiLean.Runtime.LiteralEvaluation CertiLean.RuntimeLimits.lean64 (Compiler.LCNF.LitValue.nat i.trailingZeros) state\n    after result (NumberOp.Step)"]
-/
#guard_msgs in
#eval claimDomains ``NumberRoute.count.certified.refines #[``Int.trailingZeros, ``Nat.add]

/--
info: #["UInt64.ofNatLT: arguments = [v, proof] ∧ CertiLean.Source.Model.NatRep state n v ∧ n < UInt64.size (NumberOp.Step)"]
-/
#guard_msgs in
#eval claimDomains ``NumberRoute.bounded.certified.refines #[``UInt64.ofNatLT]

end CertiLeanTest.Certify.ReportAgreement
