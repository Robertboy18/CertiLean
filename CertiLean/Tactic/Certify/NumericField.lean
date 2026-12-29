/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.NumericField
public import CertiLean.Tactic.Certify.CallArguments

/-!
# Constructor fields with natural or integer payloads

A parameter can contain several fields. The projection is determined by
its constructor layout. Its position in the object array may differ from
its position in the source because of scalar or erased fields.
-/

public meta section

namespace CertiLean.Tactic.Certify

open Lean Meta Elab Compiler.LCNF CertiLean.EndToEnd CertiLean.EmitC
open Lean.Elab.Term (TermElabM)

namespace NumericFieldCall

/-- The only operations are a getter, a checked retain, and a return
of the retained field. No postprocessing of the word is allowed. -/
def position? (d : Decl .impure) : Option (Nat × Nat) := do
  let .code (.let val (.inc id 1 true false (.return result))) := d.value | none
  guard (result == val.fvarId && id == result)
  let .oproj index arg := val.value | none
  let i ← d.params.findIdx? (·.fvarId == arg)
  return (i, index)

/-- Ignore erased fields and separately stored scalars. The object array
uses the slot numbers computed for each constructor by the compiler. -/
def sourceField (ctor : Name) (index : Nat) : MetaM Nat := do
  let layout ← getCtorLayout ctor
  for f in layout.fieldInfo, i in [:layout.fieldInfo.size] do
    if let .object slot _ := f then
      if slot == index then return i
  throwError "no object at position {index} in {ctor}"

/-- Project the same object slot in every alternative. All alternatives
must supply a payload of the chosen numerical type. -/
private def branches (x type result : Expr) (n : Name) (levels : List Level)
    (ctors : List Name) (index : Nat) : MetaM Expr := do
  let args := type.getAppArgs
  let motive ← withLocalDeclD `v type fun v => mkLambdaFVars #[v] result
  let cases := mkConst (mkCasesOnName n) (.succ .zero :: levels)
  let mut term := mkAppN cases (args ++ #[motive, x])
  for ctor in ctors do
    let pos ← sourceField ctor index
    let mk := mkAppN (mkConst ctor levels) args
    let branch ← forallTelescopeReducing (← inferType mk) fun ys _ => do
      let some value := ys[pos]? | throwError "missing constructor field"
      mkLambdaFVars ys (← Direct.payload value result)
    term := mkApp term branch
  return term

/-- Find the numerical field from the original object, independently of
the result equation. A quotient must have a lift whose function on every
representative is exactly this projection. Only its congruence proof is
reused to construct the projection on the quotient. -/
partial def field (x : Expr) (index : Nat) (result source : Expr)
    (seen : NameSet := {}) : MetaM Expr := do
  let type ← whnf (← inferType x)
  let .const n levels := type.getAppFn | throwError "expected a constructor type"
  guard (!seen.contains n)
  let seen := seen.insert n
  if n == ``Quot then
    let #[base, _] := type.getAppArgs | throwError "expected a quotient"
    let (``Quot.lift, #[_, _, _, f, respects, arg]) := (← whnf source).getAppFnArgs
      | throwError "expected a quotient lift"
    let projection ← withLocalDeclD `v base fun v => do
      mkLambdaFVars #[v] (← field v index result source seen)
    unless ← isDefEq arg x <&&> isDefEq f projection do
      throwError "quotient lift differs from the field projection"
    return ← mkAppM ``Quot.lift #[projection, respects, x]
  let info ← getConstInfoInduct n
  guard (info.numIndices == 0)
  -- A projection from a structure is a single read, even if another
  -- constructor field recursively contains values of the same type.
  if let some single ← hasTrivialStructure? n then
    return ← field (.proj n single.fieldIdx x) index result source seen
  if let [ctor] := info.ctors then
    return ← Direct.payload (.proj n (← sourceField ctor index) x) result
  guard (!info.isRec)
  branches x type result n levels info.ctors index

/-- Prove the readback equation in the source telescope. When the source
uses a match, check each constructor of the argument separately. -/
def agree (applied arg : Expr) : MetaM Expr := do
  let goal := (← whnf (← inferType applied)).bindingDomain!
  let some (_, lhs, rhs) := goal.eq? | throwError "expected a source equation"
  if ← isDefEq lhs rhs then return mkApp applied (← mkEqRefl lhs)
  let eqn ← mkFreshExprMVar goal
  for branch in ← eqn.mvarId!.cases arg.fvarId! do
    branch.mvarId.refl
  return mkApp applied (← instantiateMVars eqn)

/-- The source result determines which of the two number readings to use. -/
def kind? (spec : Name) : MetaM (Option Name) := do
  let info ← getConstInfo spec
  forallTelescopeReducing info.type fun _ type =>
    withLocalDeclD `y type fun y => do
      for e in ← Retain.payloads y do
        let t ← inferType e
        if ← isDefEq t (mkConst ``Nat) then return some ``NumericField.Kind.natural
        if ← isDefEq t (mkConst ``Int) then return some ``NumericField.Kind.integer
      return none

/-- Check the whole Clight caller and the two header operations.
The projected source payload must agree with the Lean result. -/
def add (spec : Name) (arity arg index : Nat) (kind : Name) : TermElabM KernelCost := do
  let name := spec ++ `certified.total
  let input := mkCIdent (spec ++ `certified.input)
  let caller := mkCIdent (spec ++ `certified.function)
  let slot := Syntax.mkNumLit (toString arg)
  let idx := Syntax.mkNumLit (toString index)
  let k := mkCIdent kind
  let checked ← elabClosed name (← `(NumericField.total $input
    ((NumericField.inspect $caller $slot $idx).get (by decide +kernel)) $k
    ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
    rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  let type := mkConst (if kind == ``NumericField.Kind.natural then ``Nat else ``Int)
  let info ← getConstInfo spec
  let fn := mkConst spec (info.levelParams.map Level.param)
  let proof ← forallTelescopeReducing (← inferType fn) fun xs result => do
    unless xs.size == arity do throwError "parameter lists differ"
    let value := mkAppN fn xs
    let (view, inj) ← Direct.resultView type value
    let number ← field xs[arg]! index type (mkApp view value)
    let applied := mkAppN checked #[number, result, view, inj, value]
    mkLambdaFVars xs (← agree applied xs[arg]!)
  if proof.hasMVar then throwError "unresolved metavariables in {name}"
  addTheorem name (← inferType proof) proof
    s!"The compiled getter returns the field representing the source result of {spec}."

end NumericFieldCall

/-- Add a source theorem for an identified numeric field. A failure leaves
the original refinement and its recorded scope untouched. -/
def numericFieldTotal (spec : Name) (arity arg index : Nat) (result : Certified) :
    DecisionM Certified := do
  let some kind ← tryCatchThe Exception (NumericFieldCall.kind? spec) fun err => do
      if err.isInterrupt || err.isRuntime then throw err
      claimFails (spec ++ `certified.total) err
      return none
    | return result
  let (input, output) := if kind == ``NumericField.Kind.natural then
      (TotalRepresentation.naturalField, TotalRepresentation.natural)
    else (TotalRepresentation.integerField, TotalRepresentation.integer)
  withObjectTotal spec result "numericFieldTotal"
    { runtime := .chosen, inputs := Direct.inputScope arity [(arg, input)], output }
    (NumericFieldCall.add spec arity arg index kind)

end CertiLean.Tactic.Certify
