/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.NamedCall
public import CertiLean.Tactic.Certify.Call.Graph
public import CertiLean.Tactic.Certify.CallArguments
public import CertiLean.Tactic.Certify.Discharge
public import CertiLean.Tactic.Certify.ObjectIndexRoute

/-!
# Source equations for direct calls

Find a call of a distinct Lean function in the definition of a wrapper.
Check the live operands in order, including any erased structure wrappers.
The kernel then checks the source equation and the complete emitted caller.
-/

public meta section

namespace CertiLean.Tactic.Certify.NamedCall

open Lean Meta Elab Compiler.LCNF
open Lean.Elab.Term (TermElabM)
open CertiLean.EndToEnd CertiLean.EmitC CertiLean.CompCert.V318

/-- A reduced-arity entry or a forwarding stub is distinct from the
source declaration. Its contract still names the actual C entry. -/
def sourceName (entry : Name) : Name :=
  entry.modifyBase fun
    | .str name "_redArg" | .str name "_forward" => name
    | name => name

/-- Require the whole live field of the caller's parameter, including
when the callee expects a subtype with an additional proof. -/
private def sameInput (x arg : Expr) : MetaM Bool := do
  let candidates ← Retain.payloads x
  for value in ← Retain.payloads arg do
    let type ← inferType value
    for y in candidates do
      if (← isDefEq (← inferType y) type) && (← isDefEq y value) then return true
  return false

/-- Expose calls through chains of transparent aliases and through the
single live field of a constructor. Stop at a repeated head, so unrolling
a recursive definition is never part of the wrapper search. -/
private partial def findCall? (minArgs : Nat) (callee : Name) (body : Expr) (seen : NameSet := {}) :
    MetaM (Option Expr) := do
  let body := body.consumeMData.headBeta
  -- A nested partial application may still be waiting for arguments
  -- passed through an alias. Do not stop there while unfolding its head.
  if let some call := body.find? fun e =>
      e.isAppOf callee && e.getAppNumArgs >= minArgs && !e.hasLooseBVars then
    return some call
  if let .proj _ _ x := body then return ← findCall? minArgs callee x seen
  let some head := body.getAppFn.constName? | return none
  if seen.contains head then return none
  let seen := seen.insert head
  match (← getEnv).find? head with
  | some (.ctorInfo ctor) =>
    let args := body.getAppArgs.extract ctor.numParams
    let #[arg] ← args.filterM fun x => return !(← isProof x) | return none
    findCall? minArgs callee arg seen
  | some (.defnInfo info) =>
    unless info.safety == .safe do return none
    let some more ← unfoldDefinition? body | return none
    findCall? minArgs callee (← zetaReduce more) seen
  | _ => return none

/-- Prepared locals precede the C parameters in the virtual argument list.
The erased state token, if present, is still a Lean argument. -/
private structure Site where
  entry : Name
  origins : List (Option Name)
  params : Array Nat
  positions : Array Nat

/-- Number of prepared locals, in reverse order before the parameters. -/
private def Site.loads (site : Site) : Nat := site.origins.length

/-- Read just enough of the impure body to propose an operand map. A
reference increment on a permanent object may have vanished. The shape
check on the emitted body rejects any remaining effect before the call. -/
private partial def site? (d : Decl .impure) (k : Code .impure)
    (loaded : List (FVarId × Option Name) := []) : Option Site := do
  match k with
  | .inc _ _ _ _ next _ => site? d next loaded
  | .let decl next =>
    if let .pap fn args := decl.value then
      guard args.isEmpty
      return ← site? d next ((decl.fvarId, some fn) :: loaded)
    let .fap entry args := decl.value | none
    if let .return out := next then
      guard (out == decl.fvarId)
      let params := (Array.range d.params.size).filter fun i => !d.params[i]!.type.isVoid
      let vars := (loaded.map Prod.fst).toArray ++ params.map fun j => d.params[j]!.fvarId
      let mut positions := #[]
      for arg in args do
        let .fvar x := arg | continue
        if d.params.any (fun p => p.fvarId == x && p.type.isVoid) then continue
        let some slot := vars.findIdx? (· == x) | none
        positions := positions.push slot
      guard (!positions.isEmpty && positions.toList.Nodup)
      guard (loaded.all fun (x, _) => args.any fun | .fvar y => x == y | _ => false)
      return ⟨entry, loaded.map Prod.snd, params, positions⟩
    guard args.isEmpty
    site? d next ((decl.fvarId, none) :: loaded)
  | _ => none

/-- Check the source operands against the permutation read from the C body.
The erased type and proof arguments are still components of the packed
source application, so dependent result types retain their indices. -/
private def application (value : Expr) (callee : Name) (site : Site) (xs : Array Expr) : MetaM Expr := do
  let some body ← unfoldDefinition? value | throwError "no wrapper body for {value}"
  let body ← zetaReduce body
  let some call ← findCall? site.positions.size callee body
    | throwError "no direct call to {callee}"
  let args ← call.getAppArgs.filterM fun e => do
    if (← isProof e) || (← isTypeFormerType (← inferType e)) then return false
    if let some j := xs.findIdx? (· == e) then return site.params.contains j
    return true
  unless args.size == site.positions.size do throwError "the live parameter lists differ"
  for arg in args, j in site.positions do
    if j < site.loads then
      if arg.hasFVar then throwError "the prepared argument {arg} depends on a parameter"
      if let some fn := site.origins[j]! then
        let original := fn.modifyBase fun | .str n "_boxed" => n | n => n
        unless arg.getAppFn.isConstOf original do
          throwError "the closure {fn} does not implement the source operand {arg}"
    else
      let x := xs[site.params[j - site.loads]!]!
      unless ← sameInput x arg do throwError "the emitted call does not pass {arg}"
  return call

/-- Assemble an extraction for the kernel without evaluating the option
during elaboration. This is only used for data in Type. Checking the final
declaration forces the option to have an actual value. -/
private def extract (o : Expr) : MetaM Expr := do
  let type ← inferType o
  unless type.isAppOfArity ``Option 1 do throwError "expected an option"
  return mkApp3 (mkConst ``Option.get [0]) type.appArg! o (← mkEqRefl (mkConst ``Bool.true))

/-- The helper list is a candidate only. The proof of `DirectCall.Prepared`
covers membership of the entry, all reachable calls and the exact ABI. -/
private def checks (ns : Name) (d : Decl .impure) (site : Site)
    (recording : Recording) : TermElabM (Array Expr) := do
  let config := if ← Direct.inlineHelpers ns then Config.lp64InlineClosure else Config.lp64
  let .ok e := evaluate config recording | throwError "cannot lower the caller"
  let some definition := e.definitions.find? (·.declaration.name == d.name)
    | throwError "missing caller"
  let id := LP64ClightContext.sourceIdentifier definition.definition.name
  -- An inline header includes extra bodies which may be external in the actual unit.
  let .ok header := config.header | throwError "missing header"
  let _ :: helpers := Calls.reachedFunctions (header.definitions ++ e.lowered.definitions) id
    | throwError "missing entry"
  let entry := site.entry
  let input := mkConst (ns ++ `input)
  let a := Syntax.mkNumLit (toString (site.params.size + site.loads))
  let n := Syntax.mkNumLit (toString site.positions.size)
  let positions ← Term.exprToSyntax (Calls.quote site.positions.toList)
  let slots ← elabClosed (ns ++ `total)
    (← `((⟨$a, $positions, rfl, by decide, by decide⟩ : DirectCall.Slots $n)))
  let ops := toExpr site.origins.reverse
  let call ← extract (mkApp2 (mkConst ``DirectCall.prepared?) input ops)
  let layout := mkProj ``Prod 0 call
  let df ← extract (mkApp2 (mkConst ``DirectCall.target?) input ops)
  let goal := mkApp7 (mkConst ``DirectCall.Prepared) input layout (mkProj ``Prod 1 call)
    (mkRawNatLit site.positions.size) slots df (Calls.quote helpers)
  let target := mkApp4 (mkConst ``DirectCall.Resolves) input (toExpr entry)
    (mkApp (mkConst ``DirectCall.Layout.callee) layout) df
  let resolved ← Meta.mkExpectedTypeHint (← dischargeChecks target (·.isAppOf ``DirectCall.Resolves)) target
  let ctor := mkAppN (mkConst ``DirectCall.Prepared.mk) goal.getAppArgs
  let h ← mkAppM ``DirectCall.Resolves.member #[resolved]
  let ok ← forallTelescope (← inferType ctor) fun xs _ => do
    let fields ← xs.mapM fun x => do
      let field ← inferType x
      if field.isAppOf ``Membership.mem then return h
      if let some (_, lhs, _) := field.eq? then
        if lhs.isAppOf ``CertiLean.Source.Claim.callsClosedCheckKey then
          return ← Calls.closedProof lhs.appFn!.appArg! lhs.appArg! (Calls.indexCalls (helpers.length + 1))
      dischargeChecks field fun t =>
        t.isAppOf ``DirectCall.Slots.Matches || t.isAppOf ``DirectCall.Load.Safe ||
        t.isAppOf ``DirectCall.Load.Verified
    return mkAppN ctor fields
  return #[ok, toExpr entry, resolved]

/-- Use the callee constant itself in the implementation contract.
The wrapper appears only in the separately checked result equation. -/
private def add (spec : Name) (d : Decl .impure) (site : Site)
    (recording : Recording) : TermElabM KernelCost := do
  let entry := site.entry
  let fn ← mkConstWithLevelParams spec
  let name := spec ++ `certified.total
  let proof ← forallBoundedTelescope (← inferType fn) (some d.params.size)
      (whnfType := true) fun xs _ => do
    unless xs.size == d.params.size do throwError "parameter lists differ"
    let result := mkAppN fn xs
    let call ← application result (sourceName entry) site xs
    let args := call.getAppArgs
    let ok ← checks (spec ++ `certified) d site recording
    let proof ← Direct.applySource ``DirectCall.Prepared.delegates ok call.getAppFn args.size
      (fun _ => pure args) result
    mkLambdaFVars xs proof
  let proof ← instantiateMVars proof
  if proof.hasMVar then throwError "unresolved metavariables in {name}"
  -- Resolving a function pointer can traverse the full recorded definition
  -- table. Use the same recursion bound as for the recording itself.
  withOptions (maxRecDepth.set · recordingRecDepth) <| addTheorem name (← inferType proof) proof
    s!"The C wrapper of {spec} returns the source result when the callee {entry} implements \
      {sourceName entry} on the represented arguments, including prepared globals and closures. \
      Each once cell read must be ready. Each allocation must satisfy its contract. \
      Reachable external calls must be functional."

/-- Attempt a single named call after stronger, closed proofs. A wrapper's
own lifted worker cannot provide an independent source equation. -/
def total (spec root : Name) (recording : Recording) (result : Certified) :
    DecisionM Certified := do
  if result.total?.isSome then return result
  let some d := recording.internalized.declarations.find? (·.name == root) | return result
  let .code k := d.value | return result
  let some site := site? d k | return result
  let entry := site.entry
  let callee := sourceName entry
  if callee == root || callee == spec then return result
  let env ← getEnv
  unless env.contains (spec ++ `certified.input) && env.contains (spec ++ `certified.function) do
    return result
  let some (.defnInfo info) := env.find? callee | return result
  unless info.safety == .safe && (Lean.Compiler.getImplementedBy? env callee).isNone &&
      (← noTotalReason? callee).isNone do return result
  let used := site.positions.toList.filterMap fun j =>
    if j < site.loads then none else some (site.params[j - site.loads]!, TotalRepresentation.calleeValue)
  let erased := (Array.range d.params.size).toList.filterMap fun j =>
    if d.params[j]!.type.isVoid then some (j, TotalRepresentation.calleeErased) else none
  let inputs := Direct.inputScope d.params.size (used ++ erased)
  let closures := site.origins.countP Option.isSome
  -- Optional proof search cannot discard the checked operational theorem.
  attemptOr (withObjectTotal spec result "namedCallTotal"
    { runtime := .callee entry callee (site.loads - closures) closures, inputs, output := .calleeValue }
    (add spec d site recording)) fun error => do
      claimFails (spec ++ `certified.total) error
      return result

end CertiLean.Tactic.Certify.NamedCall
