/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.Closure.World
import CertiLean.EndToEnd.Closing.FilledClosures
import CertiLean.EndToEnd.Body.Search
import CertiLean.Tactic.Certify.Route.SuffixClaim

/-!
# The runs of closures that a claim assumes

The claim of a function whose bodies apply closures has a hypothesis on the functions of these
closures: their calls are runs of C functions of the same program. `closureRuns?` reads that
hypothesis off the statement of the theorem, for every route, and says which functions it covers:
those of the closures that the module gets from elsewhere, first of all from the arguments, and
those that the bodies of the module partially apply themselves. The report has it in the field
`closuresRun`, apart from `premises`, which names it for some routes only (`namedRunPremises`).

This is code of the report: it states no theorem.
-/

namespace CertiLeanCertify

open Lean Meta
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318.Concrete.Runtime

/-- The functions whose runs a form of the hypothesis is about. -/
inductive RunsCovered where
  /-- Every function. -/
  | all
  /-- Every function but those of the list that is the argument at this position. -/
  | except (argument : Nat)
  /-- The functions of the list that is the argument at this position. -/
  | only (argument : Nat)
  deriving BEq

/-- The forms of the hypothesis of a claim on the runs of the functions of closures. Every other
definition of the library that names one of them is a certificate of a body, the predicate of a claim
(`closureRunClaims`), or built of these forms and in the list itself. -/
def closureRunForms : List (Name × RunsCovered) := [
  (``CalleesRun, .all),
  (``CalleesRunWith, .all),
  (``CertiLean.EndToEnd.Closing.CalleesRunWithin, .all),
  (``CertiLean.EndToEnd.Closing.CalleeRunWithin, .all),
  (``CountedApplicationsRefine, .all),
  (``CountedApplicationsRefineWith, .all),
  (``ApplicationsKeep, .all),
  (``ClosureNodes, .all),
  (``CertiLean.EndToEnd.Closing.ArgumentClosuresRun, .except 6),
  (``CertiLean.EndToEnd.Closing.BuiltClosuresRun, .only 6),
  (``CertiLean.EndToEnd.RouteForeignClosures, .except 5),
  (``CertiLean.EndToEnd.RouteForeignClosuresAt, .except 5)]

/-- The predicates of claims that state one of these forms in their definition. -/
def closureRunClaims : List Name := [
  ``CertiLean.EndToEnd.HeaderSuffixClosuresRefines,
  ``CertiLean.EndToEnd.HeaderRouteClosuresModuleCallRefines,
  ``CertiLean.EndToEnd.RouteClosuresModuleCallRefines,
  ``CertiLean.EndToEnd.RouteFunction.Refines]

/-- The form of the hypothesis that `e` is an application of. -/
def closureRunForm? (e : Expr) : Option (Name × RunsCovered) :=
  closureRunForms.find? fun (form, _) => e.isAppOf form

/-- What the statement of a claim assumes about the runs of the functions of closures. -/
structure ClosureRuns where
  /-- The forms of the hypothesis in the statement (`closureRunForms`), each once. -/
  hypotheses : Array Name := #[]
  /-- Whether the hypothesis covers the closures that no body of the module builds: those that come
  from the arguments, and those from the results of other functions, from fields and from closed
  terms. -/
  arguments : Bool := false
  /-- The functions that a body of the module partially applies and that the hypothesis covers, so
  the claim does not derive their runs from a certificate; none when the statement names no
  declaration, or one that does not reduce. -/
  built? : Option (Array Name) := some #[]
  deriving BEq, Repr, Inhabited

/-- The types of the parts of a declaration that can hold a `let` of a partial application. -/
def declarationParts : List Name :=
  [``Decl, ``DeclValue, ``Code, ``Cases, ``Alt, ``FunDecl, ``LetDecl, ``LetValue]

/-- Whether a value of type `type` can hold a partial application: it is a part of a declaration
(`declarationParts`), or a list or an array of such parts. -/
partial def holdsPartialApplication (type : Expr) : Bool :=
  let type := type.consumeMData
  if type.isAppOfArity ``List 1 || type.isAppOfArity ``Array 1 then
    holdsPartialApplication type.appArg!
  else type.getAppFn.constName?.any declarationParts.contains

/-- `found` with the functions that `e` partially applies, a value of a type of
`holdsPartialApplication`: the names of its `let` values `LetValue.pap`, read off the head normal
forms of the kernel. It throws when a part does not reduce to a constructor. -/
partial def partiallyApplied (e : Expr) (found : Array Name := #[]) : MetaM (Array Name) := do
  let e ← CertiLean.Tactic.Body.kernelWhnf e
  let some (.ctorInfo info) := e.getAppFn.constName?.bind (← getEnv).find?
    | throwError "no constructor:{indentExpr e}"
  let arguments := e.getAppArgs
  if info.name == ``LetValue.pap then
    let some name ← CertiLean.Tactic.Body.decodeName arguments[info.numParams]!
      | throwError "no name:{indentExpr e}"
    return if found.contains name then found else found.push name
  let mut found := found
  let mut type := info.type
  for argument in arguments do
    let .forallE _ domain body _ := type | break
    if holdsPartialApplication domain then found ← partiallyApplied argument found
    type := body.instantiate1 argument
  return found

/-- The inputs of a certificate that the statement `type` names, directly or inside the definitions
of the certificate that it names (a component `certified` in the name): the constants of type
`Closing.Input`. -/
def certificateInputs (env : Environment) (type : Expr) : Array Name := Id.run do
  let mut pending := type.getUsedConstants
  let mut seen : NameHashSet := {}
  let mut inputs := #[]
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    if seen.contains name || !name.components.contains `certified then continue
    seen := seen.insert name
    let some (.defnInfo info) := env.find? name | continue
    if info.type.isConstOf ``CertiLean.EndToEnd.Closing.Input then inputs := inputs.push name
    else pending := pending ++ info.type.getUsedConstants ++ info.value.getUsedConstants
  return inputs

/-- The functions that the bodies of the module of a claim partially apply, for the statement `type`
with the conclusion `conclusion`: those of the declarations and lists of declarations among the
arguments of the conclusion, and when it has none, as a claim from argument trees, those of the
declarations of every input that the statement names (`certificateInputs`). None when it names no
declaration at all. -/
def modulePartialApplications (type conclusion : Expr) : MetaM (Option (Array Name)) := do
  let env ← getEnv
  let declarations ← conclusion.consumeMData.getAppArgs.filterM fun argument => do
    let type := (← instantiateMVars (← inferType argument)).consumeMData
    return type.isAppOf ``Decl || type.isAppOfArity ``List 1 && type.appArg!.isAppOf ``Decl
  let inputs := if declarations.isEmpty then certificateInputs env type else #[]
  let declarations := declarations ++ inputs.map fun input =>
    mkApp (mkConst ``CertiLean.EndToEnd.Closing.Input.declaration) (mkConst input)
  if declarations.isEmpty then return none
  let mut found := #[]
  for declaration in declarations do found ← partiallyApplied declaration found
  return some found

/-- The hypotheses in `e` on the runs of the functions of closures: its largest subterms that are
applications of a form of `closureRunForms`. -/
def runHypotheses (e : Expr) : MetaM (Array Expr) := do
  let found ← IO.mkRef #[]
  e.forEachWhere (stopWhenVisited := true) (closureRunForm? · |>.isSome) fun e =>
    found.modify (·.push e)
  found.get

/-- `type` with its conclusion unfolded as long as that is one of the predicates `closureRunClaims`,
so that the hypotheses in their definitions are binders. -/
partial def unfoldedClaim (type : Expr) : MetaM Expr :=
  forallTelescope type fun binders conclusion => do
    unless closureRunClaims.any conclusion.isAppOf do return type
    let some unfolded ← unfoldDefinition? conclusion
      | throwError "the predicate of the claim does not unfold:{indentExpr conclusion}"
    mkForallFVars binders (← unfoldedClaim unfolded)

/-- **The runs of closures that the claim of statement `type` assumes**, none when it has no such
hypothesis. The names that the bodies of the module partially apply come from the declarations that
the statement names (`modulePartialApplications`). A claim from filled once cells says what it assumes
in its last argument, a statement about the module of its function (`EndToEnd.AfterCells`), whose
definition is unfolded; its other arguments are about the whole program. -/
def closureRuns? (type : Expr) : MetaM (Option ClosureRuns) := do
  forallTelescope (← unfoldedClaim type) fun binders conclusion => do
    -- Every assignment and static-plan variant keeps the same continuation last.
    let after := conclusion.isApp && conclusion.appArg!.isAppOf ``CertiLean.EndToEnd.AfterCells.closures ||
      conclusion.isAppOf ``CertiLean.EndToEnd.FilledCellRuns ||
      conclusion.isAppOf ``CertiLean.EndToEnd.EvaluatedCellRuns
    let conclusion := if after then conclusion.appArg! else conclusion
    let stated := (← if after then unfoldDefinition? conclusion else pure none).getD conclusion
    let mut hypotheses ← runHypotheses stated
    for binder in binders do hypotheses := hypotheses ++ (← runHypotheses (← inferType binder))
    if hypotheses.isEmpty then return none
    let applied? ← try modulePartialApplications type conclusion catch _ => pure none
    let names? (list : Expr) : MetaM (Option (Array Name)) := do
      try
        let elements ← CertiLean.Tactic.Body.listElements list
        return (← elements.mapM CertiLean.Tactic.Body.decodeName).mapM id
      catch _ => return none
    let mut runs : ClosureRuns := {}
    for hypothesis in hypotheses do
      let some (form, covered) := closureRunForm? hypothesis | continue
      let covered? ← match covered with
        | .all => pure applied?
        | .except argument =>
            let certified? ← names? (hypothesis.getArg! argument)
            pure do return (← applied?).filter (!(← certified?).contains ·)
        | .only argument => names? (hypothesis.getArg! argument)
      runs := {
        hypotheses := if runs.hypotheses.contains form then runs.hypotheses
          else runs.hypotheses.push form
        arguments := runs.arguments || !(covered matches .only _)
        built? := do
          let built ← runs.built?
          return (← covered?).foldl (fun built name =>
            if built.contains name then built else built.push name) built }
    return some runs

/-- What a claim of the report assumes about the runs of the functions of closures. -/
structure ClosureRunRow where
  /-- The role of the claim in the report. -/
  role : String
  /-- The theorem. -/
  claim : Name
  /-- Whether it is the claim whose premises the field `premises` gives. -/
  reported : Bool
  /-- What its statement assumes (`closureRuns?`). -/
  runs : ClosureRuns
  deriving Inhabited

/-- The rows of the claims among `claims`, each with its role, whose statements have a hypothesis on
the runs of the functions of closures; `reported?` is the claim whose premises the report gives. -/
def closureRunRows (claims : List (String × Name)) (reported? : Option Name) :
    MetaM (Array ClosureRunRow) := do
  let mut rows := #[]
  for (role, claim) in claims.eraseDups do
    let some info := (← getEnv).find? claim | continue
    let some runs ← closureRuns? info.type | continue
    rows := rows.push { role, claim, reported := reported? == some claim, runs }
  return rows

/-- The last name of a form of the hypothesis. -/
def formText (form : Name) : String := form.componentsRev.head!.toString

/-- What every form of the hypothesis leaves out. It asks for the run in the runtime without the rules
of `lean_apply_n` (nesting depth 0), where a C function that applies a closure has no run. -/
def closureRunLimit : String :=
  "without the rules of lean_apply_n, so no call is covered whose function applies a closure itself"

/-- The row in the JSON field `closuresRun`: the claim, the forms of its hypothesis, whether that
covers closures that the module does not build, and the functions that the module partially applies
itself and that it covers, `null` when they are not known, and what the hypothesis leaves out
(`closureRunLimit`). -/
def ClosureRunRow.json (row : ClosureRunRow) : Json := Json.mkObj [
  ("role", toJson row.role), ("theorem", toJson row.claim.toString),
  ("reported", toJson row.reported), ("hypotheses", toJson (row.runs.hypotheses.map formText)),
  ("arguments", toJson row.runs.arguments),
  ("built", match row.runs.built? with
    | some built => toJson (built.map toString)
    | none => Json.null),
  ("limit", toJson closureRunLimit)]

/-- The field `closuresRun` of the JSON report, when a claim has such a hypothesis. -/
def closureRunFields (rows : Array ClosureRunRow) : List (String × Json) :=
  if rows.isEmpty then [] else [("closuresRun", Json.arr (rows.map (·.json)))]

/-- What `runs` says, for the plain report. -/
def ClosureRuns.text (runs : ClosureRuns) : String :=
  let sources := (if runs.arguments then ["a closure that the module does not build"] else []) ++
    match runs.built? with
    | none => ["a closure that it builds, if there is one"]
    | some built => if built.isEmpty then [] else
        [s!"the closures that it builds of {", ".intercalate (built.toList.map toString)}"]
  s!"every call of {" and of ".intercalate sources} is a run of its C function \
    {closureRunLimit} ({", ".intercalate (runs.hypotheses.toList.map formText)})"

/-- The lines of the plain report under a certified function on the hypotheses `rows` of its claims,
one for each text with the roles of its claims. -/
def closureRunLines (rows : Array ClosureRunRow) : Array String :=
  let texts := rows.foldl (init := #[]) fun texts row =>
    if texts.contains row.runs.text then texts else texts.push row.runs.text
  texts.map fun text =>
    let roles := rows.filterMap fun row => if row.runs.text == text then some row.role else none
    s!"  closures run ({", ".intercalate roles.toList}): {text}"

end CertiLeanCertify
