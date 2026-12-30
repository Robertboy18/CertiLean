/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Module
public import CertiLean.Tactic.Certify.Publication.Guards
public import CertiLean.Tactic.Certify.Publication.SuppliedReader

/-! # Reading a registered supplier from a checked counted module

Reuse the initialization order, plan, switch layout, declarations, source
fuel and operation contracts from the generated proofs. All recovered
information is checked again in the type of `Supplier.Checked`.
-/

public meta section

namespace CertiLean.Tactic.Certify.Publication

open Lean Lean.Meta Lean.Elab Lean.Compiler.LCNF
open CertiLean.EndToEnd CertiLean.EndToEnd.IOPublication
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Source.Model

/-- The domain of the next argument, without reducing its body. -/
private def domain (fn : Expr) : MetaM Expr := do
  let .forallE _ type _ _ ← inferType fn | throwError "missing supplier argument"
  return type

/-- The kernel will compare both sides of this equation. Keep the
right-hand side to avoid copying the whole recorded computation. -/
private def byRefl (type : Expr) : MetaM Expr := do
  let some (_, _, rhs) := type.eq? | throwError "expected a supplier equation"
  mkEqRefl rhs

/-- Prove the next equations by reduction at the recorded input. -/
private def equations (fn : Expr) (count : Nat) : MetaM Expr := do
  let mut proof := fn
  for _ in [:count] do
    proof := mkApp proof (← byRefl (← domain proof))
  return proof

/-- Discharge an equation for every argument with one lambda term. -/
private def allRefl (type : Expr) : MetaM Expr :=
  forallTelescope type fun xs body => do mkLambdaFVars xs (← byRefl body)

/-- The supplying declaration in the initialization section and the
two functions used to emit its object-valued statement group. -/
def registration (input key : Expr) (index : Nat) (selected : Bool := false) : MetaM Expr := do
  unless key.isAppOfArity ``Prod.mk 4 do throwError "expected an external name and symbol"
  let name := key.getArg! 2
  let slot := key.appArg!
  let resolved := mkApp (mkConst ``Closing.Input.resolved) input
  let env ← mkAppM ``Resolve.FunctionSection.environment #[resolved]
  let locals ← mkAppM ``Resolve.FunctionSection.localDeclarations #[resolved]
  let declaration := mkApp (mkConst ``Closing.Input.declaration) input
  let d ← mkAppM ``Array.getD #[locals, mkRawNatLit index, declaration]
  let supplier ← mkAppM ``Surface.FunctionDefinition.name
    #[mkApp (mkConst ``Closing.Input.definition) input]
  let fn ← mkAppM ``Signature.name #[← mkAppM ``Decl.toSignature #[declaration]]
  let (rule, count, place, checks) ← if selected then do
      let first ← mkAppM ``IOPublication.primary #[env, name]
      pure (mkApp6 (mkConst ``IOPublication.of_selected) env d slot supplier fn first,
        9, ``IOPublication.selected, 6)
    else
      pure (mkApp5 (mkConst ``IOPublication.of_object) env d slot supplier fn,
        10, ``IOPublication.registered, 7)
  let group ← equations rule count
  let proof ← equations (mkApp5 (mkConst place) input name slot (mkRawNatLit index) d) checks
  return mkApp proof group

/-- Recover the checked kernel proof of an earlier generated theorem. -/
private def proofOf (name : Name) : MetaM Expr := do
  let some proof := (← getConstInfo name).value? (allowOpaque := true)
    | throwError "missing generated proof {name}"
  return proof

/-- Read the ordered initialization proof with its original binders. -/
private def withOrder (ns : Name) (use : Array Expr → Array Expr → MetaM Expr) : MetaM Expr := do
  lambdaTelescope (← proofOf (ns ++ `initializer_runs)) fun xs core => do
    unless xs.size == 4 && core.isAppOfArity ``AfterCells.FromTie.orderedRuns 29 do
      throwError "expected ordered initializer calls over a foreign table"
    use xs core.getAppArgs

/-- Ask for the final frontier in the same source replay that proves
the ordinary initializer theorem. Reuse its proof of success by projection. -/
private def withFrontier (hooks : Module.Hooks) (ns : Name) (proof : Expr) :
    Term.TermElabM Expr := do
  lambdaTelescope proof fun xs body => do
    let #[gives, _, _] := xs | throwError "expected a table replay"
    unless body.isAppOfArity ``OrderedRuns.replay 17 do throwError "expected a source replay"
    let args := body.getAppArgs
    let data := #[args[15]!, args[4]!, args[2]!, args[5]!, args[7]!]
    let lhs := mkAppN (mkConst ``Supplier.frontier) data
    let candidate := lhs.replaceFVar gives (mkConst ``ForeignAnswers.none)
    if candidate.hasFVar then throwError "open supplier frontier"
    let .lit (.natVal n) ← ofExceptKernelException (Kernel.whnf (← getEnv) {} candidate)
      | throwError "unresolved supplier frontier"
    if n == 0 then throwError "source replay of supplier dependencies failed"
    let start := mkRawNatLit n
    let name := ns ++ `source_frontier
    let type ← mkForallFVars #[gives] (← mkEq lhs start)
    let value ← mkLambdaFVars #[gives] (← mkEqRefl start)
    discard <| hooks.addTheorem name type value
      "The source initialization succeeds at this final address for every answer relation."
    let checked := mkAppN (mkConst ``Supplier.fromFrontier) (data.push start)
    let checked := mkApp2 checked (← mkDecideProof (← domain checked)) (mkApp (mkConst name) gives)
    mkLambdaFVars xs (mkApp body.appFn! checked)

/-- Retain the ordinary initializer theorem under its original name
and type. Only the stronger frontier equation evaluates the replay. -/
def supplierHooks (hooks : Module.Hooks) (ns : Name) : Module.Hooks :=
  { hooks with addTheorem := fun name type proof doc => do
    if name == ns ++ `refines_initial_cells then
      hooks.addTheorem name type (← withFrontier hooks ns proof) doc
    else hooks.addTheorem name type proof doc }

/-- The supplier's own contract table, layout and tag switch. -/
private def builtData (ns : Name) : MetaM (Expr × Expr × Expr) := do
  forallTelescope (← getConstInfo (ns ++ `refines_built)).type fun xs type => do
    unless type.isAppOfArity ``BuiltRuns 9 && xs.size == 6 do
      throwError "expected a built-memory supplier"
    let runtime ← inferType xs[2]!
    let prims := type.getArg! 5
    unless runtime.isAppOfArity ``RouteRuntime 4 &&
        prims.isAppOfArity ``CertiLean.Runtime.Primitives.closeCalls 2 &&
        prims.appArg!.isAppOfArity ``CertiLean.Runtime.Primitives.withWarmCells 2 do
      throwError "expected a supplier closed over its own cells"
    let base := prims.appArg!.getArg! 0
    unless base.isAppOfArity ``routePrims 2 do throwError "missing supplier primitives"
    return (runtime.appArg!, type.getArg! 0, base.appArg!)

/-- Assemble the concrete data checked by the registration, startup and
body proofs. No block numbers or cell indices are guessed here. -/
private def fileData (ns : Name) (row first second : Nat) : MetaM Expr := do
  let ready := (← getConstInfo (ns ++ `source_frontier)).type.getForallBody
  let some (_, lhs, start) := ready.eq? | throwError "missing supplier frontier"
  unless lhs.isAppOfArity ``Supplier.frontier 5 do throwError "missing supplier replay"
  let fuel := lhs.getArg! 0
  let (asked, need, smallTags) ← builtData ns
  let op := mkApp2 (mkConst ``atIndex) (mkRawNatLit row) (← mkEqRefl (toExpr true))
  withOrder ns fun xs args => do
    let units ← mkLambdaFVars #[xs[0]!] args[14]!
    let order ← mkLambdaFVars #[xs[0]!] args[15]!
    let file := mkAppN (mkConst ``Supplier.mk) #[args[3]!, asked, need, args[1]!, args[5]!,
      args[6]!, units, order, args[23]!, args[25]!, args[26]!, args[27]!, smallTags,
      op, mkRawNatLit first, mkRawNatLit second, fuel, start]
    if file.hasFVar || file.hasLooseBVars then throwError "open supplier data"
    return file

/-- Reuse the existing proof of initializer readiness with the
registered symbol reserved throughout the calls. -/
private def startupProof (ns : Name) (key known : Expr) : MetaM Expr :=
  withOrder ns fun xs args => do
    let ok ← mkEqRefl (toExpr true)
    let proof := mkAppN (mkConst ``IOPublication.startup)
      (args.extract 1 29 ++ #[key, known, ok, ok])
    mkLambdaFVars (xs.extract 0 3) proof

/-- Check the erased argument at the actual recorded parameter type. -/
private def typedProof (type : Expr) : MetaM Expr := do
  unless type.isAppOfArity ``ParametersTyped 2 do throwError "missing supplier parameters"
  let params ← ofExceptKernelException (Kernel.whnf (← getEnv) (← getLCtx) (type.getArg! 0))
  unless params.isAppOfArity ``List.cons 3 do throwError "missing erased parameter"
  let param := params.getArg! 1
  let ty ← mkAppM ``Param.type #[param]
  let tag ← equations (mkApp2 (mkConst ``GeneratedValueType.tagged) (mkRawNatLit 0) ty) 1
  return mkApp6 (mkConst ``ParametersTyped.cons) param params.appArg!
    (mkConst ``CertiLean.Runtime.Value.erased) (mkApp (mkConst ``List.nil [0])
      (mkConst ``CertiLean.Runtime.Value)) tag (mkConst ``ParametersTyped.nil)

/-- The two literal prefix equations check the request and the
operation, including both its visible and erased arguments. -/
private def requestProof (type : Expr) : MetaM Expr := do
  let check ← ofExceptKernelException (Kernel.whnf (← getEnv) (← getLCtx) type)
  unless check.isAppOfArity ``And 2 do throwError "missing byte request"
  let a := check.getArg! 0
  let b := check.getArg! 1
  return mkApp4 (mkConst ``And.intro) a b (← byRefl a) (← byRefl b)

/-- Check every layout implication independently. -/
private def extendsProof (type : Expr) : MetaM Expr := do
  let mut proof := mkAppN (mkConst ``RouteNeeds.Extends.mk) type.getAppArgs
  for _ in getStructureFields (← getEnv) ``RouteNeeds.Extends do
    proof := mkApp proof (← mkDecideProof (← domain proof))
  return proof

/-- Prove the checked error test on each allocation shape. -/
private def errorProof (file : Expr) : MetaM Expr := do
  let mut proof := mkApp (mkConst ``Supplier.errorCheck) file
  for _ in [:5] do
    proof := mkApp proof (← allRefl (← domain proof))
  return proof

/-- Check the entire supplier in the environment that holds the
individual body and ordered startup proofs. -/
def addSupplier (hooks : Module.Hooks) (ns : Name) (key : Expr)
    (index row first second : Nat) : TermElabM Expr := do
  let fileName := ns ++ `supplier
  let data ← fileData ns row first second
  -- Each table has its own outer answer binder. This also lets the
  -- report checker validate every occurrence of the answer variable.
  let mut fields := data.getAppArgs
  for (i, suffix) in [(6, `supplier_units), (7, `supplier_order)] do
    let table := fields[i]!
    hooks.addDefinition (ns ++ suffix) (← inferType table) table
      "The supplier's initializer data for every foreign answer relation."
    fields := fields.set! i (mkConst (ns ++ suffix))
  hooks.addDefinition fileName (mkConst ``Supplier) (mkAppN data.getAppFn fields)
    "The registered supplier, its exact runtime obligations and its initializer order."
  let file := mkConst fileName
  let known ← registration data.getAppArgs[0]! key index
  let row ← equations (mkApp (mkConst ``ByteRow.mk) data.getAppArgs[13]!) 4
  let row := mkApp row (mkLambda `x .default (mkConst ``Answer) (mkConst ``True.intro))
  let mut proof := mkApp4 (mkConst ``Supplier.Checked.mk) file key known row
  proof := mkApp proof (← requestProof (← domain proof))
  proof ← equations proof 1
  proof := mkApp proof (← allRefl (← domain proof))
  proof := mkApp proof (← mkDecideProof (← domain proof))
  proof ← equations proof 1
  proof := mkApp proof (← extendsProof (← domain proof))
  proof ← equations proof 1
  proof := mkApp proof (← typedProof (← domain proof))
  proof := mkApp proof (← allRefl (← domain proof))
  proof ← equations proof 1
  proof := mkApp proof (← mkDecideProof (← domain proof))
  proof := mkApp proof (mkConst (ns ++ `source_frontier))
  proof := mkApp4 proof (← successProof file) (← errorProof file)
    (← startupProof ns key known) (mkConst (ns ++ `refines_built))
  let name := ns ++ `established
  discard <| hooks.addTheorem name (mkApp2 (mkConst ``Supplier.Checked) file key)
    (← instantiateMVars proof)
    "The registered supplier executes after its dependencies, with every supported byte or error reply."
  return mkConst name

end CertiLean.Tactic.Certify.Publication
