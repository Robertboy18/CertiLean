/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import Lean.Compiler.LCNF.Basic
public import Lean.Elab.Command

/-!
# The coverage inventory of impure LCNF

A `Coverage.Row` records, for one constructor of Lean's impure LCNF syntax (`LetValue` or
`Code` of `Lean.Compiler.LCNF`), the general results of this library that cover it: the
`CalleeBodyReady` constructors of the framed body certificate, the framed recursive steps those
constructors use, the located recursive steps that are not yet part of the framed certificate,
the `certilean` fragments whose bodies may contain the constructor, the per-example
definition-to-Clight corollaries, and the open obligation. The rows cite declarations by
`` ``name `` literals, so a module that states rows does not elaborate once a cited declaration
no longer exists.

`Coverage.impureConstructors` reads the constructors of a `Purity`-indexed inductive from the
environment and keeps those an impure value may use: the constructors with no field of type
`pu = .pure`. `Coverage.check` fails unless the rows of a table name exactly these constructors,
in declaration order, so a constructor that a new Lean release adds makes the check fail.
`Coverage.markdown` renders the tables as markdown, citing every declaration with its module
path and line; `Coverage.run` checks the tables and the inventory gate, and writes the markdown
to the file the environment variable `CERTILEAN_COVERAGE_OUT` names when it is set.

The inventory gate (`Coverage.gate`) requires of every impure constructor a node of the body
validator, a framed recursive step and a rule of the ownership checker (`Coverage.Requirement`),
or an `Exemption` that gives the reason. It fails on a missing requirement without an exemption
and on a stale exemption (of a requirement the row meets). The `#guard_msgs` of the inventory pins
the number of exemptions. The gate does not check that the set of exemptions only shrinks.

The requirements are nominal: `Row.meets` checks only that a cited name exists (a constructor of
`CalleeBodyReady` for the validator node, a non-empty list of names for the framed step and the
ownership rule; a name literal that does not resolve fails elaboration), not what it states. A
`yes` cell says that the cited results exist, not that they cover every use of the constructor.
The `yes` of `Code.uset` and `Code.sset` in both columns is a restricted claim: it cites
`BodyReadyWith.constructorSetters` and the framed constructor `let` step, which cover only the
setter chain after a constructor. So is the `yes` of `LetValue.pap` in both columns: it cites
`BodyReadyWith.pap`, which asks `counted = true`, and the counted step
`LocatedEntryRelation.countedPapLetRecursive`, which cover only counted bodies.

The proof column records compiler IR → C refinement. A framed or located step is a
component of that proof. These rows do not establish partial correctness against a
source specification or total correctness of the compiled function.
The examples of a row are in the existential form `ReturnsCorrectly`: the Clight
function has a run returning the value of the Lean definition.
-/

@[expose] public section

namespace CertiLean.Tactic.Coverage

open Lean Meta Elab Command

/-- The general results that cover one impure LCNF constructor, and what remains open. -/
structure Row where
  /-- The constructor, for example `Lean.Compiler.LCNF.LetValue.box`. -/
  construct : Name
  /-- The `CalleeBodyReady` constructors that certify the construct in a callee body. -/
  ready : List Name := []
  /-- The framed recursive steps the `CalleeBodyReady` constructors use. -/
  framed : List Name := []
  /-- Located recursive steps (compiler IR → C refinement) for the construct outside the framed certificate. -/
  located : List Name := []
  /-- The readiness predicates that reject the construct before any simulation applies. -/
  rejectedBy : List Name := []
  /-- The constructors of `Fragment` or `ObjectFragment` whose bodies `certilean` certifies
  and which may contain the construct. -/
  fragments : List Name := []
  /-- Definition-to-Clight corollaries of certified examples that use the construct, in the
  existential form `ReturnsCorrectly` (some run returns the value of the Lean definition). -/
  examples : List Name := []
  /-- The declarations that state the rule of the ownership checker for the construct, for example
  a kernel-checked test that the checker accepts a body with it. -/
  ownership : List Name := []
  /-- What is not covered: the open obligation, in one sentence. -/
  obligation : String

/--
Whether the binder type `type` is `pu = .pure` for the `Purity` index, after removing the
`autoParam` annotation that the `:= by purity_tac` default adds.
-/
def isPureEquation (type : Expr) : Bool :=
  let type := type.cleanupAnnotations
  type.isAppOfArity ``Eq 3 && type.appArg!.isConstOf ``Lean.Compiler.LCNF.Purity.pure

/--
The constructors of the inductive `inductiveName`, in declaration order, that an impure value may
use: those with no field of type `pu = .pure`.
-/
def impureConstructors (inductiveName : Name) : MetaM (List Name) := do
  let some (.inductInfo info) := (← getEnv).find? inductiveName
    | throwError "coverage: {inductiveName} is not an inductive type"
  info.ctors.filterM fun constructor => do
    let constructorInfo ← getConstInfo constructor
    forallTelescope constructorInfo.type fun fields _ => do
      let pure ← fields.anyM fun field => return isPureEquation (← inferType field)
      return !pure

/-- Check that `rows` name exactly the impure constructors of `inductiveName`, in order. -/
def check (inductiveName : Name) (rows : List Row) : MetaM Unit := do
  let expected ← impureConstructors inductiveName
  let actual := rows.map (·.construct)
  for constructor in expected do
    unless actual.contains constructor do
      throwError "coverage: no row for the impure constructor {constructor}"
  for constructor in actual do
    unless expected.contains constructor do
      throwError "coverage: {constructor} is not an impure constructor of {inductiveName}"
  unless actual == expected do
    throwError "coverage: the rows of {inductiveName} are not in declaration order {expected}"

/-- The requirements of the inventory gate (`gate`) for each impure constructor. -/
inductive Requirement where
  /-- A node of the body validator: in `Row.ready`, a constructor of the certificate that the
  validator builds (`CalleeBodyReady`, through `BodyModule.validate_sound`). -/
  | validator
  /-- A framed recursive step in `Row.framed`. -/
  | framed
  /-- A rule of the ownership checker in `Row.ownership`. -/
  | ownership
  deriving BEq

/-- The requirements, in the order of the columns of the gate table. -/
def Requirement.all : List Requirement := [.validator, .framed, .ownership]

/-- The name of a requirement in messages and in the gate table. -/
def Requirement.text : Requirement → String
  | .validator => "validator node"
  | .framed => "framed step"
  | .ownership => "ownership rule"

/-- An exemption from the inventory gate: the row of `construct` need not meet `requirement`, for
the reason `reason`. -/
structure Exemption where
  /-- The constructor, as in `Row.construct`. -/
  construct : Name
  /-- The requirement that the row does not meet. -/
  requirement : Requirement
  /-- Why the requirement is not met, in one sentence. -/
  reason : String

/-- Whether `row` meets `requirement`. A validator node is a name in `row.ready` that is a
constructor of the inductive `certificate`, the certificate that the body validator builds. -/
def Row.meets (certificate : Name) (row : Row) : Requirement → MetaM Bool
  | .validator => row.ready.anyM fun name => do
      match (← getEnv).find? name with
      | some (.ctorInfo info) => return info.induct == certificate
      | _ => return false
  | .framed => return !row.framed.isEmpty
  | .ownership => return !row.ownership.isEmpty

/-- The exemption in `exemptions` of `construct` from `requirement`, if any. -/
def exemptionOf? (exemptions : List Exemption) (construct : Name) (requirement : Requirement) :
    Option Exemption :=
  exemptions.find? fun exemption =>
    exemption.construct == construct && exemption.requirement == requirement

/--
The inventory gate. Fail unless the row of every constructor of `tables` meets every
`Requirement` (`Row.meets certificate`) or has an exemption from it in `exemptions`; fail on an
exemption from a requirement that its row meets (a stale exemption, which must go), on an
exemption whose constructor has no row, and on two exemptions of a constructor from one
requirement. Return the numbers of requirements met and exempted. A requirement is met when the
cited names exist (`Row.meets`); this check does not check that the exemptions only shrink.
-/
def gate (certificate : Name) (tables : List (Name × List Row)) (exemptions : List Exemption) :
    MetaM (Nat × Nat) := do
  let rows := tables.flatMap (·.2)
  for exemption in exemptions do
    unless rows.any (·.construct == exemption.construct) do
      throwError "inventory: the exemption of {exemption.construct} names no row"
    let same := exemptions.filter fun other =>
      other.construct == exemption.construct && other.requirement == exemption.requirement
    if same.length > 1 then
      throwError "inventory: two exemptions of {exemption.construct} from the \
        {exemption.requirement.text}"
  let mut met := 0
  for row in rows do
    for requirement in Requirement.all do
      let exempted := (exemptionOf? exemptions row.construct requirement).isSome
      if ← row.meets certificate requirement then
        if exempted then
          throwError "inventory: {row.construct} has a {requirement.text}: remove its exemption"
        met := met + 1
      else if !exempted then
        throwError "inventory: {row.construct} has no {requirement.text} and no exemption"
  return (met, exemptions.length)

/-- The claim level the cited results reach for a row. -/
def Row.level (row : Row) : String :=
  let operational :=
    if !row.fragments.isEmpty then "IR → C: certify"
    else if !row.ready.isEmpty then "IR → C: framed step"
    else if !row.located.isEmpty then "IR → C: located step"
    else if !row.rejectedBy.isEmpty then "none: rejected"
    else "none"
  if row.examples.isEmpty then operational else operational ++ "; examples, existential form"

/-- The prefixes `markdown` leaves out of declaration names. -/
def namePrefixes : List Name :=
  [`CertiLean.CompCert.V318.Concrete.Runtime, `CertiLean.EmitC.Simulation,
    `CertiLean.EndToEnd, `CertiLean.Source, `CertiLean.Runtime, `CertiLean,
    `Lean.Compiler.LCNF]

/-- `name` without the first prefix of `namePrefixes` it has. -/
def shortName (name : Name) : Name :=
  match namePrefixes.find? (·.isPrefixOf name) with
  | some namePrefix => name.replacePrefix namePrefix .anonymous
  | none => name

/-- The source path of the module `module`: under `tests/` for the test library. -/
def modulePath (module : Name) : String :=
  let path := "/".intercalate (module.components.map toString) ++ ".lean"
  if (`CertiLeanTest).isPrefixOf module then "tests/" ++ path else path

/-- A declaration as the table cites it: its short name, and its module path and line. -/
def cite (name : Name) : MetaM String := do
  let env ← getEnv
  let location ← match env.getModuleIdxFor? name, ← findDeclarationRanges? name with
    | some index, some ranges =>
        pure s!" (`{modulePath env.header.moduleNames[index.toNat]!}:{ranges.selectionRange.pos.line}`)"
    | _, _ => pure ""
  return s!"`{shortName name}`{location}"

/-- The cell of a list of declarations: the citations, separated by line breaks. -/
def cell (names : List Name) : MetaM String := do
  if names.isEmpty then return "none"
  return "<br>".intercalate (← names.mapM cite)

/-- The markdown table of `rows`. -/
def table (rows : List Row) : MetaM String := do
  let header := "| Construct | `CalleeBodyReady` | Framed step | Other located steps | \
    `certilean` fragment | Proof scope | Open obligation |\n|---|---|---|---|---|---|---|\n"
  let lines ← rows.mapM fun row => do
    let fragments := if row.fragments.isEmpty then "none"
      else ", ".intercalate (row.fragments.map fun name => s!"`{shortName name}`")
    let level ← if !row.examples.isEmpty then pure s!"{row.level}: {← cell row.examples}"
      else if !row.rejectedBy.isEmpty then pure s!"{row.level} by {← cell row.rejectedBy}"
      else pure row.level
    return s!"| `{shortName row.construct}` | {← cell row.ready} | {← cell row.framed} | \
      {← cell row.located} | {fragments} | {level} | {row.obligation} |"
  return header ++ "\n".intercalate lines ++ "\n"

/-- The number of rows of `tables` whose level starts with `level`. -/
def countLevel (tables : List (Name × List Row)) (level : String) : Nat :=
  (tables.flatMap (·.2)).countP fun row => row.level.startsWith level

/-- The markdown of the inventory gate: a row per constructor with a cell per requirement, `yes`
or the number of the reason of its exemption, and the numbered reasons. -/
def gateTable (certificate : Name) (tables : List (Name × List Row))
    (exemptions : List Exemption) : MetaM String := do
  let reasons := exemptions.foldl (init := []) fun reasons exemption =>
    if reasons.contains exemption.reason then reasons else reasons ++ [exemption.reason]
  let header := "| Construct | Validator node | Framed step | Ownership rule |\n|---|---|---|---|\n"
  let lines ← (tables.flatMap (·.2)).mapM fun row => do
    let cells ← Requirement.all.mapM fun requirement => do
      if ← row.meets certificate requirement then return "yes"
      match exemptionOf? exemptions row.construct requirement with
      | some exemption => return s!"exempt ({reasons.idxOf exemption.reason + 1})"
      | none => return "missing"
    return s!"| `{shortName row.construct}` | {" | ".intercalate cells} |"
  let notes := reasons.zipIdx.map fun (reason, index) => s!"{index + 1}. {reason}"
  return header ++ "\n".intercalate lines ++ "\n\n" ++ "\n".intercalate notes ++ "\n"

/-- The markdown of the coverage tables `tables`, one per inductive. -/
def markdown (preamble : String) (tables : List (Name × List Row)) (certificate : Name)
    (exemptions : List Exemption) (met : Nat) : MetaM String := do
  let total := (tables.flatMap (·.2)).length
  let summary := s!"Of the {total} impure constructors: \
    {countLevel tables "IR → C: certify"} occur in bodies `certilean` certifies; \
    {countLevel tables "IR → C: framed step"} more have a framed step in a body certificate (the `CalleeBodyReady` column); \
    {countLevel tables "IR → C: located step"} more have only a located step; \
    {countLevel tables "none"} have no general result, {countLevel tables "none: rejected"} \
    of them because readiness rejects them. No row establishes source-level partial or total correctness. The examples \
    named in the proof scope column state that the Clight function has a run returning the value \
    of the Lean definition (`ReturnsCorrectly`).\n"
  let sections ← tables.mapM fun (inductiveName, rows) => do
    return s!"\n## `{shortName inductiveName}` ({rows.length} impure constructors)\n\n\
      {← table rows}"
  let gateSection := s!"\n## Inventory gate\n\nEvery impure constructor needs a node of the body \
    validator (a `CalleeBodyReady` constructor, which `BodyModule.validate_sound` derives from the \
    validator's acceptance), a framed step and a rule of the ownership checker, or an exemption \
    with its reason. A requirement is met when the names its row cites exist (`Row.meets`), not \
    by what they state; the `yes` of `Code.uset` and `Code.sset` covers only the setter chain \
    after a constructor (`BodyReadyWith.constructorSetters`), and that of `LetValue.pap` \
    only counted bodies (`BodyReadyWith.pap`), as do those of `Code.oset` and `Code.setTag` \
    (`BodyReadyWith.objectSet`, `BodyReadyWith.setTag`). {met} of the \
    {3 * total} requirements are met and {exemptions.length} exempted.\n\n\
    {← gateTable certificate tables exemptions}"
  return preamble ++ "\n" ++ summary ++ String.join sections ++ gateSection

/--
Check every table with `check` and the inventory gate with `gate certificate tables
exemptions`; when the environment variable `CERTILEAN_COVERAGE_OUT` is set, write the markdown to
the file it names. Log the numbers of rows checked and of requirements met and exempted.
-/
def run (preamble : String) (tables : List (Name × List Row)) (certificate : Name)
    (exemptions : List Exemption) : CommandElabM Unit :=
  liftTermElabM do
    for (inductiveName, rows) in tables do
      check inductiveName rows
    let (met, exempted) ← gate certificate tables exemptions
    if let some path ← IO.getEnv "CERTILEAN_COVERAGE_OUT" then
      IO.FS.writeFile path (← markdown preamble tables certificate exemptions met)
    let counts := tables.map fun (inductiveName, rows) => s!"{rows.length} {shortName inductiveName}"
    logInfo m!"coverage: {", ".intercalate counts} constructors checked; inventory gate: {met} \
      requirements met, {exempted} exempted"

end CertiLean.Tactic.Coverage
