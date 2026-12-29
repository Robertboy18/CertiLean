/- Released under Apache 2.0 license as described in the file LICENSE. -/

module

import all CertiLean.Tactic.Certify.Reduction

public import CertiLeanCertify.Blockers
public import CertiLean.Tactic.Certify.Capture

/-!
# One Infoview report per function

Use the same search and audit as `certilean`. On a rejection, explain the module route
using the same analysis as `certify --blockers`. Its candidates are diagnostic only.
-/

public meta section

namespace CertiLean.Tactic.Certify

open Lean Elab Command CertiLeanCertify.Blockers

/-- Certify a function and display all checked claims, open levels and axiom dependencies. -/
syntax (name := certifyInfo) "#certilean " ident : command

private def assembly : MessageData :=
  m!"Level 3 · Lean source → assembly   not run (requires a separate compilation proof)"

/-- Keep the theorem links live in Infoview. A computation theorem need not involve LCNF. -/
private def report (f : Name) (c : Certified) (used : Array Name)
    (readback? : Option Name) (captures : Array Name) : MessageData := Id.run do
  let mut lines := #[m!"{f} · under the conditions of each theorem"]
  let claim := fun (n : Name) => MessageData.ofConst (mkConst n)
  let ir := m!"Level 1 · Optimized Lean → C"
  let source := m!"Level 2 · Lean source → C"
  lines := lines.push (if c.kind == .refines then m!"{ir}   proved by {claim c.refines}"
    else m!"{ir}   no separate refinement theorem")
  if let some n := c.total? then
    lines := lines.push m!"{source}   proved by {claim n}"
    if c.totalScope?.any (fun s => s.runtime matches .callback) then
      lines := lines.push m!"Requires the runtime to implement the callback on represented inputs"
    if let some scope := c.totalScope? then
      if !c.extraTotals.isEmpty || scope.inputs.contains .storedInteger ||
          (scope.output == .closureResult && captures.isEmpty) then
        lines := lines.push m!"  {scope.text}"
    if !c.extraTotals.isEmpty then
      for (name, scope) in c.extraTotals do
        lines := lines.push m!"  {claim name} [{scope.text}]"
  else if let some read := readback? then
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

/-- Report once and keep rejections as Lean errors. -/
@[command_elab certifyInfo] def elabCertifyInfo : CommandElab := fun stx => do
  let `(#certilean $id) := stx | throwUnsupportedSyntax
  let f ← liftCoreM (resolveConst id)
  let saved ← getEnv
  try
    let (cert, used) ← certifyAudited (← `(certilean $id))
    let env ← getEnv
    let readback? := if cert.fragment == groundConstantFragment then
        staticReadback? env f
      else none
    -- A layout or payload theorem is optional. A failing audit may discard
    -- this extension, never the refinement that has already passed its audit.
    let (captures, used) ← try
        let captures ← liftTermElabM <| Capture.generate f cert
        if captures.isEmpty then
          pure (captures, used)
        else
          let (bad, extra) ← liftCoreM (Axioms.audit captures Axioms.defaultAllowed)
          unless bad.isEmpty do Axioms.assertAxioms captures Axioms.defaultAllowed
          pure (captures, (used ++ extra).toList.eraseDups.toArray)
      catch error =>
        if error.isInterrupt || error.isRuntime then throw error
        setEnv env
        liftCoreM <| claimFails (f ++ `certified.closure) error
        pure (#[], used)
    logInfo (report f cert used readback? captures)
  catch e =>
    let .error _ reason := e | throw e
    setEnv saved
    throwError (failure f saved reason)

end CertiLean.Tactic.Certify
