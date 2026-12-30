/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Tactic.Certify.Ground
public import CertiLean.Tactic.Certify.HeaderRoute

/-!
# The ground route as the verdict of a simple ground declaration

A simple ground declaration `x` has no C function: the C file has only the global that points to
its static object graph (`Direct.emitGroundItems`). `groundVerdict?` certifies `x` by the ground
route (`certifyGround`) when the route adds `x.certified.groundRefines`, of type
`∀ globals, ToClight.GroundRefines program cName globals P x F`: in the initial memory of the
program reconstructed from the recording, the pointer global `cName` of `x` holds the address of
a static object graph that represents a ground value, and, for every `globals` that gives the
functions of the closures of that value the arities of `F` (`ToClight.FunctionsAgree`; `F` is
`fun _ => none` for a value with no closure), every run of the impure body of `x` in the closed
source semantics of the declarations `P` of the recording returns a value that is that ground
value in its final heap. It needs no `GroundLayout` instance, so it covers every type. When `F` is
not `fun _ => none`, the route also adds `groundFunctions` (`Tactic.Certify.Ground`): the globals
of the end-to-end claims of every input of the recording satisfy `ToClight.FunctionsAgree F`, and
`x.certified.groundClaim` (`Closing.GroundClaim`): `x.certified.groundRefines` at every `globals`
together with that agreement. The principal certificate of the verdict is `x.certified.groundClaim`
when the route adds it and `x.certified.groundRefines` otherwise; `groundVerdict?` audits its axioms
with those of `groundFunctions` when the route adds that one.

The route can also run on several simple ground declarations at once (`groundBatch`), on one
recording that has them all (`groundBatchRecording`): the kernel evaluates the pipeline on that
recording once for all of them, and `groundVerdict?` then certifies each declaration the batch
certified without kernel work, from its `x.certified.groundRefines`.
-/

public meta section

namespace CertiLean.Tactic.Certify

open Lean Elab Term
open CertiLean.EndToEnd

/-- The fragment of the verdict of the ground route on a simple ground declaration
(`groundVerdict?`). -/
def groundConstantFragment : String := "groundConstant"

/-- Read the static data theorem only for the same definition, program and
global symbol as the refinement. This also covers a shared batch recording. -/
def staticReadback? (env : Environment) (f : Name) : Option Name := do
  let ns := certileanNamespace env f
  let name := ns ++ `groundDecoded
  let some (.thmInfo decoded) := env.find? name | none
  let some (.thmInfo refined) := env.find? (ns ++ `groundRefines) | none
  let (``CertiLean.EmitC.ToClight.GroundRefines, #[program, key, _, _, _, _]) :=
    refined.type.getForallBody.getAppFnArgs | none
  match decoded.type.getAppFnArgs with
  | (``Cached.StaticResult, #[_, p, symbol, reader, value]) =>
    guard (p == program && symbol == key && value == Lean.mkConst f)
    guard (reader.isApp && reader.appArg!.isAppOfArity ``List.nil 1)
  | (``Cached.Entry, #[_, _, _, _, _, _, _, _, _, _, cert, read, entry, _, _, k, target, _, value]) =>
    let (``Cached.StaticHolds, #[p, symbol]) := read.getAppFnArgs | none
    guard (p == program && symbol == key && value == Lean.mkConst f)
    guard (program.isAppOf ``CertiLean.EmitC.Program.Certificate.program && program.appArg! == cert)
    let .const n _ := target | none
    guard (entry == toExpr n && k == mkRawNatLit 0)
  | _ => none
  return name

/--
The certificate of the fragment `groundConstantFragment` on `f` once the ground route has added
`f.certified.groundRefines` (`groundVerdict?`): its principal certificate is `f.certified.groundClaim`
when the route added it and `f.certified.groundRefines` otherwise (kind `refines`, no return theorem
and no total), after the audit of its axioms, with those of `groundFunctions` of the recording
when the route added it. A checked Lean layout also yields an audited initial-memory
theorem `groundValue`. A checked readback yields `groundDecoded`, separate from totality
of a function call. Its heartbeats are those since `mark`.
-/
def groundCertified (f : Name) (mark : Mark) : DecisionM Certified := do
  let ns := certileanNamespace (← getEnv) f
  let refines := ns ++ `groundRefines
  let cost ← StepCost.since mark "groundRefines" [refines]
  let claim := ns ++ `groundClaim
  let principal := if (← getEnv).contains claim then claim else refines
  let functions := ns ++ `groundFunctions
  let env ← getEnv
  let value := ns ++ `groundValue
  let hasValue := env.contains value && env.contains (ns ++ `groundLayout)
  let claims := if env.contains functions then [principal, functions] else [principal]
  let decoded := ns ++ `groundDecoded
  let hasDecoded := (staticReadback? env f).isSome
  let claims := if hasValue then value :: claims else claims
  let axioms ← auditedAxioms (if hasDecoded then decoded :: claims else claims)
  let reason := if hasDecoded && (env.find? decoded).any (·.type.isAppOf ``Cached.Entry) then
      s!"{decoded} identifies the static closure with the Lean function. Its calls need a separate proof."
    else if hasDecoded then
      s!"{decoded} proves the static C data decodes to the Lean value. There is no C function to call."
    else if hasValue then
      s!"{value} proves the Lean value is represented in initial memory. There is no C function to call."
    else if principal == claim then
      "The static object contains a closure. Its layout and arity do not prove what calling it returns."
    else
      "The static object is checked against the optimized body. There is no C function to call."
  return {
    fragment := groundConstantFragment, refines := principal, returns? := none, axioms, totalReason? := some reason,
    kernelHeartbeats := #[("groundRefines", cost.heartbeats)], costs := #[cost] }

/--
Before phase S: the verdict of the ground route on `f` when `f` is a simple ground declaration
without `[init]` in `recording` (`Resolve.declarationMode`), the value of the constant
`f.certified.record`: `certifyGround` on `f` with `verdict` (which adds no `f.certified.ground`, and
fails before the kernel's work when it could not add `f.certified.groundSource`) and, when it adds
`f.certified.groundRefines`,
the certificate of the fragment `groundConstantFragment` whose principal certificate is
`f.certified.groundClaim` when the route adds it (a value with closures) and that theorem otherwise
(kind `refines`, no return theorem and no total), after the audit of its axioms. Its heartbeats are
those of the whole route, elaboration and kernel. `none` for another declaration and when
`f.certified.ground` exists already. When `f.certified.groundRefines` exists already (the route
on a batch with `f`, `groundBatch`), the certificate from it (`groundCertified`), without the
route. The error of the route (its first 600 characters) when it fails
(at a heartbeat or recursion limit too) or adds no `f.certified.groundRefines` (no
`f.certified.groundSource`); the environment is then the one before the route, and phase S rejects
`f` with that reason after its own (`certifyRecorded`), and with what the route says of it under
the option `certified.ground` (`groundRejection`).
-/
def groundVerdict? (f : Name) (recording : Recording) :
    DecisionM (Option (Except String Certified)) := do
  let environment := recording.emitEnvironment
  unless EmitC.Resolve.declarationMode environment true f == .simpleGround &&
      !environment.hasInitAttr f do
    return none
  let ns := certileanNamespace (← getEnv) f
  let refines := ns ++ `groundRefines
  let env ← getEnv
  if env.contains (ns ++ `ground) then return none
  let mark ← Mark.now
  if env.contains refines then return some (.ok (← groundCertified f mark))
  let before ← Before.now
  -- Ground values can close over an entire file of functions. Use the
  -- ordinary recording depth for that same kernel evaluation.
  let route : TermElabM (Except String (Array Name)) :=
    attemptOr (.ok <$> withOptions (maxRecDepth.set · recordingRecDepth)
      (certifyGround (ns ++ `record) recording #[f] true))
      fun error => return .error ((← error.toMessageData.toString).take 600).toString
  let names ← match ← (route : DecisionM (Except String (Array Name))) with
    | .ok names => pure names
    | .error reason => return some (.error reason)
  unless names.contains refines do
    before.restore
    return some (.error s!"the ground route adds no {refines}")
  return some (.ok (← groundCertified f mark))

/-- The name of the recording of a batch of simple ground declarations whose first declaration is
`x` (`groundBatch`): `x.certified.batch.record`. The route adds the constants it shares among the
declarations of the batch under `x.certified.batch`, so `x.certified.record`, the recording of `x`
alone, stays free. -/
def groundBatchRecordName (x : Name) : Name := x ++ `certified ++ `batch ++ `record

/-- The recording of the declarations `targets` of the current module, closed under the local
declarations they use, as `recordDeclaration` records one declaration: without the chains of the
closed terms they read when they and the declarations they use are more than
`Once.maxDeclarations`, and an error for a recording over certify's size limit
(`Size.tooLarge?`). -/
def groundBatchRecording (targets : Array Name) : CoreM Recording := do
  let (used, _) ← Compiler.LCNF.collectUsedDecls targets
  let full := targets ++ (used.map (·.name)).filter (!targets.contains ·)
  let cut := full.size > Once.maxDeclarations
  let names ← if cut then do
      let (used, _) ← EmitC.Resolve.collectUsedDeclsCut targets
      pure (targets ++ (used.map (·.name)).filter (!targets.contains ·))
    else pure full
  let recording ← match ← recordOf (← getMainModule) names cut with
    | .ok recording => pure recording
    | .error message => throwError "certilean_record: {message}"
  if let some reason := Size.tooLarge? recording then
    throwError "certilean_record: {reason}"
  return recording

/--
The ground route on the simple ground declarations `targets` at once: `certifyGround` with
`verdict` on the `Recording` constant `recordName`, whose value is `recording`, a recording that
has all of them (`groundBatchRecording`, added under `groundBatchRecordName`). The kernel evaluates
the pipeline on the recording once (`groundEvaluation_eq` under the recording namespace), and the
route adds `x.certified.groundRefines` for each `x` of `targets` it certifies; `groundVerdict?` then
certifies `x` from it without kernel work. The statements are those of the route on `x` alone,
with the program and the declarations of the larger recording. The targets with
`x.certified.groundRefines`, or the error of the route (its first 600 characters) when it fails, at a
heartbeat or recursion limit too, or when some target fails its checks before the kernel's work
(`certifyGround`); the environment is then the one before the route.
-/
def groundBatch (recordName : Name) (recording : Recording) (targets : Array Name) :
    TermElabM (Except String (Array Name)) := do
  let route : TermElabM (Array Name) := do
    let names ← withOptions (maxRecDepth.set · recordingRecDepth)
      (certifyGround recordName recording targets true)
    return targets.filter fun x => names.contains (x ++ `certified ++ `groundRefines)
  attemptOr (.ok <$> route)
    fun error => return .error ((← error.toMessageData.toString).take 600).toString

end CertiLean.Tactic.Certify
