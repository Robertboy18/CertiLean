/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Evaluation.Retain
public import CertiLean.EndToEnd.Certify.Payload
public import CertiLean.Tactic.Certify.ObjectIndexRoute

/-!
# Source equations of retaining wrappers

The lowered code selects a parameter. Compare that parameter with the
safe application, unwrapping structures with one data field as needed.
The generated theorem checks the entire function and all its external
calls. The source equation and the injectivity of each observation are
independent of the generated code.
-/

public meta section

namespace CertiLean.Tactic.Certify

open Lean Meta Elab Compiler.LCNF CertiLean.EndToEnd CertiLean.EmitC CertiLean.CompCert.V318
open Lean.Elab.Term (TermElabM)

namespace Retain

/-- Recognize a single increment of an argument and a return of the same
argument. Parameter positions include the slots for erased arguments. -/
def parameter? (d : Decl .impure) : Option (Nat × Bool) := do
  let .code (.inc a 1 check false (.return b)) := d.value | none
  guard (a == b)
  let i ← d.params.findIdx? (·.fvarId == a)
  guard (EmitC.Direct.isObjectType d.params[i]!.type)
  return (i, check)

/-- A container of subtypes has the same elements after proof erasure.
Use the container's map injection law to recover equality of the entire result. -/
private def forgetProofs (checked arg value : Expr) : TermElabM Expr := do
  let source ← inferType arg
  let target ← inferType value
  let some head := target.getAppFn.constName? | throwError "not a container"
  let map := mkCIdent (head ++ `map)
  let inj := mkCIdent (head ++ `map_inj_right)
  let forget := mkCIdent (head ++ `attach_map_subtype_val)
  unless (← getEnv).contains (head ++ `attach_map_subtype_val) do throwError "no map law for {head} ({target})"
  Term.withoutErrToSorry do
    let view ← Term.elabTermAndSynthesize (← `($map Subtype.val)) (← mkArrow target source)
    let injective ← Term.elabTermAndSynthesize
      (← `(by
        intro a b h
        exact ($inj (f := Subtype.val) (fun _ _ e => Subtype.ext e)).mp h))
      (← mkAppM ``Function.Injective #[view])
    let same ← Term.elabTermAndSynthesize (← `(by apply $forget))
      (← mkEq (mkApp view value) arg)
    mkAppM ``Keep.total #[checked, arg, view, injective, value, same]

/-- Prove a change of index by reducing each reachable constructor.
The equality parameter rules out impossible branches. -/
private def branchAgreement (xs : Array Expr) (target : Expr) : MetaM Expr := do
  for h in xs do
    let some (_, lhs, rhs) := (← inferType h).eq? | continue
    -- An equality between free indices needs no constructor split.
    if lhs.isFVar && rhs.isFVar then
      if let some proof ← observing? do
        let goal ← mkFreshExprSyntheticOpaqueMVar target
        for branch in ← goal.mvarId!.cases h.fvarId! do
          branch.mvarId.hrefl
        instantiateMVars goal
      then return proof
    for side in [lhs, rhs] do
      unless side.isApp do continue
      let t := side.appArg!
      unless t.isFVar && xs.contains t do continue
      if let some proof ← observing? do
        let goal ← mkFreshExprSyntheticOpaqueMVar target
        for branch in ← goal.mvarId!.cases t.fvarId! do
          let eq := branch.subst.get h.fvarId!
          unless eq.isFVar do throwError "index equality was consumed"
          for leaf in ← branch.mvarId.cases eq.fvarId! do
            leaf.mvarId.hrefl
        instantiateMVars goal
      then return proof
  throwError "no index transport identifies the retained payload"

/-- Carry the retained payload through a dependent return. A universe
lift, when present, also has no runtime fields beyond the payload. -/
private def dependent (checked arg value : Expr) (xs : Array Expr) : TermElabM Expr := do
  let dom ← inferType value
  let u ← getLevel dom
  let v ← getLevel (← inferType arg)
  let (view, inj) ← if ← isLevelDefEq u v then
      pure (mkApp (mkConst ``id [u]) dom, mkApp (mkConst ``Function.injective_id [u]) dom)
    else do
      let up := mkApp (mkConst ``PULift.up [u,u]) dom
      let ty ← mkAppM ``Function.Injective #[up]
      let proof ← Term.withoutErrToSorry <|
        Term.elabTermAndSynthesize (← `(by intro a b h; cases h; rfl)) ty
      pure (up, proof)
  let eq ← mkAppM ``HEq #[mkApp view value, arg]
  let e ← (← unfoldDefinition? value).mapM (fun e => zetaReduce e)
  let same ← if let some term := e.filter (·.isAppOfArity ``cast 4) then
      mkAppM ``cast_heq #[term.getAppArgs[2]!, term.appArg!]
    else branchAgreement xs eq
  mkAppM ``Keep.transport #[checked, arg, view, inj, value, same]

/-- Derive the source payload equation from the fully applied safe
definition. The input projections are generated from the parameter alone. -/
private def agreement (checked arg value : Expr) : TermElabM Expr := do
  let input ← payloads arg
  withLocalDeclD `y (← inferType value) fun y => do
    for out in ← payloads y do
      if (← inferType out).containsFVar y.fvarId! then break
      let actual := out.replaceFVar y value
      for field in input do
        if ← isDefEq (← inferType field) (← inferType actual) <&&> isDefEq actual field then
          let inj ← payloadInjection y out
          let view ← mkLambdaFVars #[y] out
          return ← mkAppM ``Keep.total #[checked, field, view, inj, value, ← mkEqRefl field]
      let type ← whnf (← inferType actual)
      if type.isAppOfArity ``Quot 2 then
        let r := type.appArg!
        for field in input do
          unless ← isDefEq (← inferType field) type.getAppArgs[0]! do continue
          let q ← mkAppM ``Quot.mk #[r, field]
          unless ← isDefEq actual q do continue
          let inj ← payloadInjection y out
          let view ← mkLambdaFVars #[y] out
          return ← mkAppM ``Keep.quotient #[checked, r, field, view, inj, value, ← mkEqRefl q]
    throwError "no common payload for the retained parameter and the Lean result"

/-- Add the total theorem, keeping the exact binders of the Lean source. -/
def add (spec : Name) (arity index : Nat) (check : Bool) : TermElabM KernelCost := do
  let ns := spec ++ `certified
  let name := ns ++ `total
  let input := mkCIdent (ns ++ `input)
  let fn := mkCIdent (ns ++ `function)
  let i := Syntax.mkNumLit (toString index)
  let test ← if check then `(true) else `(false)
  let checked ← elabClosed name (← `(Keep.returns $input
    ((Keep.inspect $fn $i $test).get (by decide +kernel))
    ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  let info ← getConstInfo spec
  let fn := mkConst spec (info.levelParams.map Level.param)
  let proof ← withParameterBinders (← inferType fn) arity fun xs resultType => do
    unless xs.size == arity do throwError "parameter lists differ"
    let value := mkAppN fn xs
    -- A saturated ST action has one more argument than its C entry.
    -- Recover it only when the source returns that very token.
    if resultType.isAppOfArity ``ST.Out 2 then
      if let some proof ← observing? (do
          mkAppM ``Keep.state #[checked, xs[index]!, xs.back!, value, ← mkEqRefl value]) then
        return ← mkLambdaFVars xs (← instantiateMVars proof)
    let result ← match ← observing? (agreement checked xs[index]! value) with
      | some ok => pure ok
      | none =>
        match ← observing? (dependent checked xs[index]! value xs) with
        | some ok => pure ok
        | none => forgetProofs checked xs[index]! value
    mkLambdaFVars xs (← instantiateMVars result)
  if proof.hasMVar then throwError "unresolved metavariables in {name}"
  addTheorem name (← inferType proof) proof
    s!"The compiled function returns the object representing {spec} and retains it once."

end Retain

/-- Add a source theorem when the remaining argument is passed straight
through. A more specific total theorem always takes precedence. -/
def retainTotal (spec root : Name) (recording : Recording) (result : Certified) :
    DecisionM Certified := do
  let some d := recording.internalized.declarations.find? (·.name == root) | return result
  let some (i, check) := Retain.parameter? d | return result
  let ns := spec ++ `certified
  unless (← getEnv).contains (ns ++ `input) && (← getEnv).contains (ns ++ `function) do
    return result
  withObjectTotal spec result "retainTotal"
    { runtime := .dispatcher, inputs := [.retainedWord], output := .retainedWord }
    (Retain.add spec d.params.size i check)

end CertiLean.Tactic.Certify
