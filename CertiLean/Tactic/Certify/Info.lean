/- Released under Apache 2.0 license as described in the file LICENSE. -/

module

import all CertiLean.Tactic.Certify.Reduction

public import CertiLean.Tactic.Certify.Blockers
public import CertiLean.Tactic.Certify.Capture
public import CertiLean.Tactic.Certify.Report.Claim.Roles
public import CertiLean.Tactic.Certify.Report.Runtime

/-!
# One Infoview report per function

Use the same search and audit as `certilean`. On a rejection, explain the module route
using the same analysis as `certify --blockers`. Its candidates are diagnostic only.
-/

public meta section

namespace CertiLean.Tactic.Certify

open Lean Elab Command CertiLeanCertify CertiLeanCertify.Blockers

/-- Certify a function and display all checked claims, open levels and axiom dependencies. -/
syntax (name := certifyInfo) "#certilean " ident : command

private def assembly : MessageData :=
  m!"Level 3 · Lean source → assembly   not run (requires a separate compilation proof)"

/-- Keep each long contract folded in Infoview. Its title names the
condition even when the full predicate spans several lines. -/
private def detail (label : String) (body : String) : MessageData :=
  if body.length ≤ 90 then m!"  {label}   {body}"
  else .trace { cls := `CertiLean } m!"{label}" #[m!"{body}"]

/-- Read the exact statement named on this line, including restrictions
that appear in its definition instead of the theorem's leading binders. -/
private def conditions (f claim : Name) : MetaM (Array MessageData) := do
  let env ← getEnv
  let reading ← readClaim f (← takenBy f) claim
  let mut lines := #[detail "Runtime and scope" reading.scope]
  if let some memory := reading.memories? then
    lines := lines.push (detail "Reached memory" memory.predicate)
    for condition in memory.others do
      lines := lines.push (detail "Other memory requires" condition)
  if let some runs := reading.closures? then
    lines := lines.push (detail
      (if runs.arguments then "Caller’s callbacks" else "Constructed closures") runs.text)
  if let some premises := reading.premises? then
    for premise in premises do
      lines := lines.push (detail "Requires" premise)
  else
    lines := lines.push m!"  Unclassified conditions · inspect {MessageData.ofConst (mkConst claim)}"
  let domains := domainTexts reading.domains reading.tagsBounded ++ (← rowDomains claim f)
  for domain in domains.toList.eraseDups do
    lines := lines.push (detail "Argument domain" domain)
  for name in reading.runs do
    lines := lines.push m!"  Requires initialization of {name}"
  for name in claimAssumptions env [claim] do
    lines := lines.push m!"  Assumption   {name}"
  return lines

/-- Derive both runtime consequences from an existing counted closure
certificate. Skip functions that would need a second certification. -/
private def runtimeResults (env : Environment) (f : Name) (added : Array Name) :
    Term.TermElabM (Option RuntimeClaims) := do
  let ns := f ++ `certified
  let some source ← closureClaim? ns added | return none
  let root := codeName env f
  let claims ← RouteEverywhere.addBeside root ns (some source)
  let some claim := claims.head? | return none
  let some result := runtimeClaims? env (← getEnv) claim.scope
    | throwError "no checked runtime consequences for {f}"
  return some result

/-- Keep the theorem links live in Infoview. A computation theorem need not involve LCNF. -/
private def report (env : Environment) (f : Name) (c : Certified) (used : Array Name)
    (readback? companion? : Option Name) (direct : Array (String × Name)) (captures : Array Name)
    (runtime? : Option RuntimeClaims) :
    MetaM MessageData := do
  let mut lines := #[m!"{f}"]
  let claim := fun (n : Name) => MessageData.ofConst (mkConst n)
  let ir := m!"Level 1 · Optimized Lean → C"
  let source := m!"Level 2 · Lean source → C"
  if let some proof := if c.kind == .refines then some c.refines else companion? then
    lines := lines.push (if c.fragment == "imports" then
        m!"{ir}   conditional on imports · {claim proof}"
      else m!"{ir}   proved by {claim proof}")
    lines := lines ++ (← conditions f proof)
  else
    lines := lines.push m!"{ir}   no separate refinement theorem"
  for (title, name) in direct do
    lines := lines.push m!"  {title}   {claim name}"
    lines := lines ++ (← conditions f name)
  if let some runs := runtime? then
    lines := lines.push m!"Any runtime   {RuntimeClaims.outcome}"
    lines := lines.push m!"  With the caller’s closure condition   {claim runs.caller}"
    lines := lines.push m!"  Over a closed world of certified functions   {claim runs.worlds}"
  if let some n := c.total? then
    lines := lines.push m!"{source}   proved by {claim n}"
    if let some scope := c.totalScope? then
      lines := lines.push (detail "Runtime" scope.runtime.text)
      let inputs := if scope.inputs.isEmpty then "none" else
        ", ".intercalate (scope.inputs.map TotalRepresentation.text)
      lines := lines.push (detail "Inputs" inputs)
      lines := lines.push (detail "Result" scope.output.text)
    else
      lines := lines ++ (← conditions f n)
    if !c.extraTotals.isEmpty then
      for (name, scope) in c.extraTotals do
        lines := lines.push m!"  {claim name} [{scope.text}]"
  else if let some read := readback? then
    if (env.find? read).any (·.type.isAppOf ``CertiLean.EndToEnd.Cached.Entry) then
      lines := lines.push m!"{source}   stored function identified by {claim read}"
      lines := lines.push m!"Calling the stored function needs a separate proof"
    else
      lines := lines.push m!"{source}   static data proved by {claim read}"
  else if c.fragment == groundConstantFragment then
    lines := lines.push m!"{source}   static data, no function call"
  else
    lines := lines.push m!"{source}   no total correctness proof"
  if let some n := captures[0]? then
    lines := lines.push m!"Closure   target and fixed arguments proved by {claim n}"
    if let some eq := captures[1]? then
      lines := lines.push m!"Source payload   {claim eq}"
    lines := lines.push m!"Application of the returned function still requires a callee proof"
  lines := lines.push assembly
  if c.kind == .computes then lines := lines.push m!"C computation   {claim c.refines}"
  for n in [c.returns?, c.returnsAtCalls?, c.returnsValue?].filterMap id do
    lines := lines.push m!"Return   {claim n}"
  let reason? := if readback?.isSome then none else c.totalReason?
  for reason in [reason?, c.returnsReason?, c.groundFallback?].filterMap id |>.eraseDups do
    lines := lines.push m!"Detail   {reason}"
  let deps := if used.isEmpty then "none" else ", ".intercalate (used.toList.map toString)
  return MessageData.joinSep (lines.push m!"Axioms   {deps}").toList Format.line

/-- Show all candidate nodes in the available local bodies, preserving the original failure. -/
private def failure (f : Name) (env : Environment) (reason : MessageData) : MessageData := Id.run do
  let mut lines := #[m!"{f}", m!"Level 1 · Optimized Lean → C   no certificate",
    m!"Level 2 · Lean source → C   no certificate", assembly, reason]
  let decls := Compiler.LCNF.impureExt.getState env
  let root := codeName env f
  if decls.contains root then
    if let some nodes := blockers? (.of env env decls) root then
      for node in nodes do
        lines := lines.push m!"{node.body} · {node.kind.text}   {node.node}"
  return MessageData.joinSep lines.toList Format.line

/-- Account for the logical dependencies of supplementary theorems as well as the main claim. -/
private def includeAxioms (used names : Array Name) : CommandElabM (Array Name) := do
  if names.isEmpty then return used
  let (bad, extra) ← liftCoreM (Axioms.audit names Axioms.defaultAllowed)
  unless bad.isEmpty do Axioms.assertAxioms names Axioms.defaultAllowed
  return (used ++ extra).toList.eraseDups.toArray

/-- Discard only the optional claims when their construction or audit fails.
Interrupts and resource limits still stop the command. -/
private def supplement {α : Type} (label : Name) (used : Array Name) (empty : α)
    (action : Term.TermElabM (α × Array Name)) : CommandElabM (α × Array Name) := do
  let before ← getEnv
  try
    let (result, names) ← liftTermElabM action
    return (result, ← includeAxioms used names)
  catch error =>
    if error.isInterrupt || error.isRuntime then throw error
    setEnv before
    liftCoreM <| claimFails label error
    return (empty, used)

/-- Report once and keep rejections as Lean errors. -/
@[command_elab certifyInfo] def elabCertifyInfo : CommandElab := fun stx => do
  let `(#certilean $id) := stx | throwUnsupportedSyntax
  let f ← liftCoreM (resolveConst id)
  let saved ← getEnv
  try
    let (cert, used) ← Command.withScope (fun s => {s with opts := certified.openCalls.set s.opts true}) <|
      certifyAudited (← `(certilean $id))
    let env ← getEnv
    let readback? := if cert.fragment == groundConstantFragment then
        staticReadback? env f
      else none
    let added := addedTheorems saved env
    -- A claim from initialized cells can be principal. The direct claims
    -- are companions of the general refinement in the same namespace.
    let scope := cert.refines.modifyBase Name.getPrefix
    -- The computation remains a separate claim. Only a body refinement added
    -- by this decision can supply its Level 1 theorem.
    let companion? := if cert.kind == .computes then
        bodyRefinement? env scope added
      else none
    let direct := #[
      ("Direct closure applications", scope ++ `refines_direct),
      ("Nested direct closure applications", scope ++ `refines_direct_built)]
    let direct := direct.filter fun (_, name) => added.contains name
    let used ← includeAxioms used (companion?.toArray ++ direct.map Prod.snd)
    let (captures, used) ← supplement (f ++ `certified.closure) used #[] do
      let names ← Capture.generate f cert
      return (names, names)
    let (runtime?, used) ← supplement (f ++ `certified.runs_in) used none do
      let some runs ← runtimeResults env f added | return (none, #[])
      return (some runs, #[runs.caller, runs.worlds])
    logInfo (← liftTermElabM <| report env f cert used readback? companion? direct captures runtime?)
  catch e =>
    let .error _ reason := e | throw e
    setEnv saved
    throwError (failure f saved reason)

end CertiLean.Tactic.Certify
