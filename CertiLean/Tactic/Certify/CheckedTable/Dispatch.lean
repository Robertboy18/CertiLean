/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public meta import CertiLean.Tactic.Certify.Address.Generate
public meta import CertiLean.Tactic.Certify.CheckedTable.Initialize
public meta import CertiLean.Tactic.Certify.Debug.Generate
public meta import CertiLean.Tactic.Certify.Debug.PrintGenerate
public meta import CertiLean.Tactic.Certify.Directory.Generate
public meta import CertiLean.Tactic.Certify.FloatData.Route
public meta import CertiLean.Tactic.Certify.FloatText.Route
public meta import CertiLean.Tactic.Certify.PersistentRef.Certify
public meta import CertiLean.Tactic.Certify.Process.Generate
public meta import CertiLean.Tactic.Certify.Scalar.PushGenerate
public meta import CertiLean.Tactic.Certify.Sharing.Generate
public meta import CertiLean.Tactic.Certify.Streams.Generate

/-!
# Checked calls in the counted route

Selection is by an external call anywhere in the transitive file. It
only chooses which proof generator to try. The generator checks the
actual module, including all nested calls and the selected call itself.
-/

public meta section

namespace CertiLean.Tactic.Certify.TableRoute

open Lean Meta Elab Compiler.LCNF
open Lean.Elab.Term (TermElabM)
open CertiLean.EndToEnd

private abbrev Generator := Module.Hooks → (String → TermElabM Unit → TermElabM Unit) →
  Module.Context → Name → Recording → Expr → TermElabM Unit

/-- A table without a startup proof publishes only the checked call. -/
private def body (check : Module.Hooks → Module.Context → Name → Recording → Expr → TermElabM Expr) :
    Generator := fun hooks _ ctx ns recording input => discard <| check hooks ctx ns recording input

/-- Audit the reached call first. Use the same prepared file for a
separate proof from startup, so failure to prove a store preserves the
reached theorem, including its original premises. -/
private def withReader
    (check : Module.Hooks → Module.Context → Name → Recording → Expr → TermElabM (Expr × Prepared))
    (use : Prepared → Name → CountedRoute.Consumption)
    (atCodes? : Option (Prepared → Name → Expr → Expr → MetaM Expr) := none) : Generator :=
  fun hooks optional ctx ns recording input => do
    let (_, p) ← check hooks ctx ns recording input
    optional "table initialization" <|
      p.startupWith hooks ctx ns recording (use p ns) (atCodes?.map (· p ns))

/-- Ordinary readers use the final initialized tables and heap. -/
private def withStartup
    (check : Module.Hooks → Module.Context → Name → Recording → Expr → TermElabM (Expr × Prepared))
    (step : Prepared → Name → Expr → Expr → Expr → MetaM Expr)
    (atCodes? : Option (Prepared → Name → Expr → Expr → MetaM Expr) := none) : Generator :=
  withReader check (fun p ns => .checked (step p ns)) atCodes?

/-- Use exactly the operations accepted by the body generators. -/
private def generator? (callee : Name) : Option Generator :=
  if (processOp? callee).isSome then
    some (withReader checkProcesses (fun p ns => .publication (processStep p ns)))
  else if callee == ``FloatArray.push then some (withStartup checkScalarPush scalarWriterStep)
  else if callee == ``FloatArray.data then some (body addFloatData)
  else if (addressOp? callee).isSome then some (withStartup checkAddress addressStep (some addressAtCodes))
  else if (sharingOp? callee).isSome then some (body addSharing)
  else if (streamOp? callee).isSome then some (body addStreams)
  else if (debugOp? callee).isSome then some (withStartup checkDebug debugStep)
  else if (traceOp? callee).isSome then some (body addTrace)
  else if (directoryOp? callee).isSome then some (withStartup checkDirectory directoryStep (some directoryAtCodes))
  else if (floatFormatOp? callee).isSome then some (withStartup checkFloatText formatterStep)
  else none

/-- Search the selected bodies, including join points and case arms.
An unrelated call elsewhere in the recording cannot select a checker. -/
private def select? (evaluation : Evaluation) (members : List Nat) : Option Generator :=
  let operation : Code .impure → Option Generator := fun
    | .let decl _ => match decl.value with
      | .fap name _ => generator? name
      | _ => none
    | _ => none
  members.findSome? fun i => do
    let d ← evaluation.definitions[i]?
    let .code code := d.declaration.value | none
    operation (← CountedRoute.firstNode? (fun node => (operation node).isSome) code)

/-- Allow a checked call to reach the last pass even when the ordinary
validator has no row for the call. -/
def untaken? (f : Name) (recording : Recording) (roots : List Name) : Option String :=
  CountedRoute.untakenUnless f recording roots fun evaluation members =>
    (select? evaluation members).isSome

/-- Check all members of a selected file in the same environment,
including the ordinary entry checks and axiom audit. -/
private def generate (run : Generator) (f ns : Name) (recording : Recording)
    (evaluation : Evaluation) (members : List Nat) : DecisionM Certified := do
  -- A table can explain a missing ordinary operation, never a missing
  -- call to another function. Check all the bodies before constructing
  -- entry proofs. Overestimate the available operations here, then check
  -- the exact indices and the selected family in the kernel as usual.
  let declarations := CountedRoute.declarationsOf evaluation members
  let reads := CountedRoute.readsOf recording evaluation members
  let possible (name : Name) :=
    if CountedRoute.possibleTarget declarations name || (generator? name).isSome ||
        familyNames.contains name
    then some 0 else none
  for d in declarations do
    let .code code := d.value | continue
    if let .error reason := CountedRoute.witness (reads.node? possible) d.name
        (CountedRoute.localNames d code) code then
      reject "G (checked calls)" s!"{d.name}: {reason}"
  let (axioms, kernelHeartbeats, costs) ←
    Forward.checkMembers f ns "G (checked calls)" evaluation members
      fun hooks optional ctx input => run hooks optional ctx ns recording input
  return {
    fragment := "contract", refines := ns ++ `refines,
    returns? := none, total? := none,
    totalReason? := some "The checked call proves agreement for terminating source runs.",
    axioms, kernelHeartbeats, nodes := CountedRoute.rootNodes evaluation members, costs }

/-- Keep the ordinary counted proof when it succeeds. A checked operation
may supply a missing body rule. Restore the entry before generating its
proof, and never retry a failed axiom audit. -/
def build (f : Name) (recording : Recording) (roots : List Name) : DecisionM Certified := do
  let ns := certileanNamespace (← getEnv) f
  let .ok evaluation := evaluate Config.lp64InlineClosure recording
    | reject "K (kernel evaluation)" "the counted route: evaluation at the inline-closure header fails"
  let members ← match CountedRoute.selectedMembers f evaluation roots [] with
    | .ok members => pure members
    | .error why => reject "S (selection)" s!"the counted route: {why}"
  match CountedRoute.checkModule recording evaluation members with
  | .error why =>
    let some run := select? evaluation members | reject "S (selection)" s!"the counted route: {why}"
    generate run f ns recording evaluation members
  | .ok () =>
    let entry ← Before.now
    tryCatchThe Rejection
      (CountedRoute.buildSelectedWith PersistentRef.certify f ns recording evaluation members)
      fun why => do
        if why.phase == "A (audit)" then throwThe Rejection why
        let some run := select? evaluation members | throwThe Rejection why
        noteDropped (ns.str "ordinary counted calls") why.summary
        entry.restore
        generate run f ns recording evaluation members

end CertiLean.Tactic.Certify.TableRoute
