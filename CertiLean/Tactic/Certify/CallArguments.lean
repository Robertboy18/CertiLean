/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.CallArguments
public import CertiLean.Tactic.Certify.Contract.Nodes
public meta import CertiLean.Tactic.Certify.Contract.Nodes
public import CertiLean.Tactic.Certify.Retain

/-!
# Source arguments and result of a direct call

The operand positions come from the impure call. The Clight proof checks
them again against the entire caller, including its ABI. An equation in the
original telescope verifies the chosen operation on these arguments.
-/

public meta section

namespace CertiLean.Tactic.Certify

open Lean Meta Elab Compiler.LCNF CertiLean.EndToEnd CertiLean.EmitC CertiLean.CompCert.V318
open Lean.Elab.Term (TermElabM exprToSyntax)

namespace Direct

/-- Look through proof-carrying wrappers to the unique runtime payload. -/
def payload (x type : Expr) : MetaM Expr := do
  for e in ← Retain.payloads x do
    if ← isDefEq (← inferType e) type then return e
  throwError "no {type} payload for {x}"

/-- The wrapper returns the result of its only instruction. -/
def returned? (d : Decl .impure) : Option (LetValue .impure) := do
  let .code (.let val (.return out)) := d.value | none
  guard (out == val.fvarId)
  return val.value

/-- Check that the operands, including the closure for an indirect call,
come directly from distinct parameter positions. -/
def parameterSlots? (d : Decl .impure) (args : Array (Arg .impure)) : Option (Array Nat) := do
  let positions ← args.mapM fun arg => do
    let .fvar id := arg | none
    d.params.findIdx? (·.fvarId == id)
  guard positions.toList.Nodup
  return positions

/-- Operand positions of a direct call to a named function. -/
def positions? (d : Decl .impure) : Option (Array Nat) := do
  let .fap _ args ← returned? d | none
  parameterSlots? d args

/-- Check the actual call shape, parameter selection, target, membership
and closed call graph. No equations for the source are assumed here. -/
def checked (ns : Name) (arity : Nat) (positions : Array Nat)
    (callee : Expr) (member : Option Expr) (helpers : List Clight.Ident) : TermElabM Expr := do
  let input := mkCIdent (ns ++ `input)
  let fn := mkCIdent (ns ++ `function)
  let n := Syntax.mkNumLit (toString positions.size)
  let a := Syntax.mkNumLit (toString arity)
  let ps ← exprToSyntax (Calls.quote positions.toList)
  let target ← exprToSyntax callee
  let proof ← match member with
    | some h => exprToSyntax h
    | none => `(mem_of_lookup (Source.Claim.lookup_of_lookupKey (by decide +kernel)))
  let fs ← exprToSyntax (Calls.quote helpers)
  elabClosed (ns ++ `total) (← `((⟨⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩,
    ⟨rfl, rfl⟩, $proof, rfl, by decide +kernel, by decide +kernel⟩ :
    DirectCall.Checked $input ((DirectCall.inspect $fn).get (by decide +kernel))
      (⟨$a, $ps, rfl, by decide +kernel, by decide +kernel⟩ : DirectCall.Slots $n)
      $target $fs)))

/-- The chosen payload determines the entire result. It may be nested
beneath more than one structure, as for positions and finite numbers. -/
def resultView (type value : Expr) : TermElabM (Expr × Expr) := do
  withLocalDeclD `y (← inferType value) fun y => do
    let field ← payload y type
    let view ← mkLambdaFVars #[y] field
    return (view, ← Retain.payloadInjection y field)

/-- Consult the actual input when choosing the helper bodies for a numeric proof.
The call route may inline helpers without producing a separate inline closure claim. -/
def inlineHelpers (ns : Name) : MetaM Bool :=
  isDefEq (mkApp (mkConst ``Closing.Input.inlineClosure) (mkConst (ns ++ `input)))
    (mkConst ``Bool.true)

/-- Preserve every binder of the Lean constant in the new source theorem. -/
def add (spec : Name) (arity : Nat) (positions : Array Nat) (type : Expr)
    (apply : Array Expr → Expr → TermElabM Expr)
    (name : Name := spec ++ `certified.total) : TermElabM KernelCost := do
  let info ← getConstInfo spec
  let fn := mkConst spec (info.levelParams.map Level.param)
  let proof ← forallTelescopeReducing (← inferType fn) fun xs _ => do
    unless xs.size == arity do throwError "parameter lists differ"
    let fields ← positions.mapM fun i => payload xs[i]! type
    mkLambdaFVars xs (← apply fields (mkAppN fn xs))
  if proof.hasMVar then throwError "unresolved metavariables in {name}"
  addTheorem name (← inferType proof) proof
    s!"The compiled function returns the Lean result of {spec} on all represented operands."

/-- Reduce the actual source equation. A Boolean index may select different
source types even when both branches have the same runtime computation. -/
def agree (applied : Expr) : TermElabM Expr := do
  let goal := (← whnf (← inferType applied)).bindingDomain!
  let some (_, lhs, rhs) := goal.eq? | throwError "expected a source equation"
  if ← isDefEq lhs rhs then return mkApp applied (← mkEqRefl lhs)
  for d in ← getLCtx do
    unless d.type.isConstOf ``Bool && goal.containsFVar d.fvarId do continue
    let x ← exprToSyntax d.toExpr
    let eqn ← Term.withoutErrToSorry <| Term.withSynthesize do
      let proof ← Term.elabTermEnsuringType (← `(by cases ($x) <;> rfl)) goal
      Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars proof
    return mkApp applied eqn
  throwError "could not verify {goal}"

end Direct

end CertiLean.Tactic.Certify
