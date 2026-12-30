/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.GroundLoad
public import CertiLean.EndToEnd.Evaluation.NamedGlobal
public import CertiLean.Tactic.Certify.Ground
public import CertiLean.Tactic.Certify.Partial

/-! # Source results for getters of static data

Select the declaration by following the getter's return value. The checked
layout refers to the actual Clight function and the global symbol in its
program. A value of function type must also match a resolved source entry.
-/

public meta section

namespace CertiLean.Tactic.Certify.Getter
open Lean Meta Elab Compiler.LCNF CertiLean.EndToEnd CertiLean.EmitC
open Lean.Elab.Term (TermElabM)
open CertiLean.EmitC.ToClight (GroundValue)

/-- Only the selected static matters. Validate its full use in the emitted body. -/
def read? (d : Decl .impure) : Option Name := do
  let .code (.let val next) := d.value | none
  let .fap f args := val.value | none
  guard args.isEmpty
  let tail := match next with | .inc _ _ _ _ k _ => k | k => k
  let .return out := tail | none
  guard (val.fvarId == out)
  return f

/-- Check the exact C getter. The loaded word may come from an installed
static image or a global slot written by a module initializer. -/
def checkedGetter (spec : Name) (key : String) : TermElabM Expr := do
  let ns := spec ++ `certified
  let input := mkCIdent (ns ++ `input)
  let name := Syntax.mkStrLit key
  let goal ← elabClosed (ns ++ `total) (← `(GroundLoad.Checked $input
      ((GroundLoad.inspect ($input).function).get (by decide +kernel)) $name))
  checkedRecord (mkAppN (mkConst ``GroundLoad.Checked.mk) goal.getAppArgs)

/-- Prove the global load on the exact slice of the file needed for its graph. -/
private def loaded (spec : Name) (e : Evaluation) (key : String) (graph : GroundValue) :
    TermElabM Expr := do
  let checked ← checkedGetter spec key
  let items := (e.fileUnit Config.lp64InlineClosure).items
  let args := #[checked, Calls.quote (groundIndices items key),
    mkRawNatLit (groundFuel e), ← groundValueExpr graph]
  let proof ← mkAppM ``GroundLoad.Checked.loaded args
  let ty := (← whnf (← inferType proof)).bindingDomain!
  return mkApp proof (← dischargeChecks ty)

/-- Read and identify a returned function with an erased prefix. -/
private def asFunction (ready : Expr) (fn : Expr) (xs : Array Expr)
    (target : Name) (symbol : String) (arity erased : Nat) : TermElabM Expr := do
  let (rhs, _) ← ReturnClosure.applyTarget xs target #[] (Array.replicate erased true)
  let (input, key) ← match (← inferType ready).getAppFnArgs with
    | (``GroundLoad.Loaded, #[i, n, _]) => pure (i, n)
    | _ => throwError "expected a checked global read"
  let cert ← mkAppM ``Closing.Input.programCertificate #[input]
  let read := mkApp2 (mkConst ``GroundLoad.Loaded) input key
  entryTarget cert read ready target symbol arity erased rhs (mkAppN fn xs)

private def generate (spec : Name) (n : Nat) (e : Evaluation)
    (key : String) (value : GroundValue) (entry? : Option Name) : TermElabM KernelCost := do
  let name := spec ++ `certified.total
  let fn ← mkConstWithLevelParams spec
  let ready ← loaded spec e key value
  let proof ← forallBoundedTelescope (← inferType fn) (some n) fun xs _ => do
    unless xs.size == n do throwError "parameter count differs from source"
    let result := mkAppN fn xs
    let body ← match entry?, value with
      | some target, .closure symbol arity fixed =>
        asFunction ready fn xs target symbol arity fixed.length
      | _, _ => do
        let some d ← typeDecoder? (← inferType result)
          | throwError "no decoder for {← inferType result}"
        Direct.agree (← mkAppM ``GroundLoad.data #[ready, d, result])
    mkLambdaFVars xs body
  let proof ← instantiateMVars proof
  if proof.hasMVar then throwError "unresolved metavariables in {name}"
  addTheorem name (← inferType proof) proof
    s!"Each call to {spec} preserving the file's initialized globals returns its source result."

/-- Require a getter body. A static definition without a call remains
a separate readback claim. -/
def total (spec root : Name) (recording : Recording) (result : Certified) :
    DecisionM Certified := do
  if result.total?.isSome || result.fragment != "ground" then return result
  let some d := recording.internalized.declarations.find? (·.name == root) | return result
  let some c := read? d | return result
  let .ok e := evaluate Config.lp64InlineClosure recording | return result
  let .ok key := groundCName e c | return result
  let .ok value := groundValue e c key | return result
  let mut entry? := none
  let mut output := TotalRepresentation.groundData
  if let .closure _ arity fixed := value then
    unless fixed.all (fun v => v matches .boxed 0) do return result
    let [(target, _, size)] := groundFunctionEntries e [value] | return result
    unless size == arity && (← getEnv).contains target do return result
    entry? := some target
    output := .closureResult
  withObjectTotal spec result "getterTotal"
    { runtime := .preserved, inputs := List.replicate d.params.size .ignored, output }
    (generate spec d.params.size e key value entry?)

/-- If a file contains a getter but no replayable initialization, connect
the result to the *other* Lean declaration whose global it loads. Keep
the value of that slot explicit in the caller's obligations. -/
def named (spec root : Name) (recording : Recording) (result : Certified) :
    DecisionM Certified := do
  if result.total?.isSome || result.fragment != "ground" then return result
  let some d := recording.internalized.declarations.find? (·.name == root) | return result
  let some target := read? d | return result
  if target == spec || target == root then return result
  let env ← getEnv
  let some (.defnInfo info) := env.find? target | return result
  unless info.levelParams.isEmpty && info.safety == .safe &&
      (Lean.Compiler.getImplementedBy? env target).isNone && (← noTotalReason? target).isNone do
    return result
  let .ok e := evaluate Config.lp64InlineClosure recording | return result
  let some global := e.functions.lookup target | return result
  let n := d.params.size
  withObjectTotal spec result "namedGlobalTotal"
      { runtime := .every, inputs := List.replicate n .ignored, output := .namedGlobal target } do
    let ok ← checkedGetter spec global.declarationCName
    let fn ← mkConstWithLevelParams spec
    let rhs := mkConst target
    let proof ← forallBoundedTelescope (← inferType fn) (some n) fun xs _ => do
      unless xs.size == n do throwError "parameter count differs from source"
      let lhs := mkAppN fn xs
      let (view, inj) ← Direct.resultView (← inferType rhs) lhs
      unless ← isDefEq rhs (mkApp view lhs) do
        throwError "{target} does not represent the result of {spec}"
      let mut proof ← mkAppM ``GroundLoad.Checked.reads #[ok, toExpr target, rhs, view, inj, lhs]
      for _ in [:2] do
        proof := mkApp proof (← dischargeChecks (← whnf (← inferType proof)).bindingDomain!)
      mkLambdaFVars xs (mkApp proof (← mkEqRefl rhs))
    let proof ← instantiateMVars proof
    let name := spec ++ `certified.total
    if proof.hasMVar then throwError "unresolved metavariables in {name}"
    addTheorem name (← inferType proof) proof
      s!"{spec} returns the word stored in the global for {target}. If that word represents \
          {target}, it represents the source result under the checked projection."

end CertiLean.Tactic.Certify.Getter
