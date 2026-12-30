/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.CallArguments
public import CertiLean.Tactic.Certify.Contract.Nodes
public meta import CertiLean.Tactic.Certify.Contract.Nodes
public import CertiLean.Tactic.Certify.Retain
meta import Lean.Meta.ArgsPacker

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

/-- Report the checked operands in source order. The impure telescope can
include type indices, proof arguments or ordinary values dropped by a
wrapper. These positions place no condition on the input relation. -/
def inputScope (arity : Nat) (used : List (Nat × TotalRepresentation)) :
    List TotalRepresentation :=
  (List.range arity).map fun i => (used.lookup i).getD .ignored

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

/-- Match the complete return values through a common payload. Each
projection is proved injective before a payload equation can be used. -/
private def align (rule : Name) (checks : Array Expr) (f arg result : Expr) : TermElabM Expr := do
  let value := mkApp f arg
  withLocalDeclD `z (← inferType value) fun z => do
    withLocalDeclD `y (← inferType result) fun y => do
      let candidates ← Retain.payloads y
      for field in ← Retain.payloads z do
        let t ← inferType field
        if t.containsFVar z.fvarId! then continue
        for out in candidates do
          unless ← isDefEq (← inferType out) t do continue
          let observe ← mkLambdaFVars #[z] field
          let view ← mkLambdaFVars #[y] out
          return ← Direct.agree (← mkAppM rule
            (checks ++ #[f, arg, observe, ← Retain.payloadInjection z field,
              view, ← Retain.payloadInjection y out, result]))
      throwError "the callee and the source return different types"

/-- A result may store a predicate as type-level data alongside the
callback's value. Keep that predicate in the readback and abstract over
the sole runtime field. The constructor must be injective in this slot. -/
private def resultField (result : Expr) : TermElabM (Expr × Expr × Expr) := do
  let type ← whnf (← inferType result)
  let some n := type.getAppFn.constName? | throwError "not an inductive return"
  let info ← hasTrivialStructure? n
  let some field := info <|> (← hasTrivialImpureStructure? n) | throwError "not a wrapper"
  let ctor ← whnf result
  unless ctor.isAppOf field.ctorName do throwError "expected the wrapper constructor"
  let index := field.numParams + field.fieldIdx
  let some payload := ctor.getAppArgs[index]? | throwError "missing runtime field"
  let embed ← withLocalDeclD `v (← inferType payload) fun v => do
    mkLambdaFVars #[v] (mkAppN ctor.getAppFn (ctor.getAppArgs.set! index v))
  check embed
  let unique ← Term.withoutErrToSorry <| Term.elabTermAndSynthesize
    (← `(by intro a b h; cases h; rfl)) (← mkAppM ``Function.Injective #[embed])
  return (payload, embed, unique)

/-- Uncurry the callee over its own telescope, including dependent
arguments. The same proof of result alignment works for a closure slot
and a named call. Both check an equation in the original source type. -/
def applySource (rule : Name) (checks : Array Expr) (fn : Expr) (arity : Nat)
    (arguments : Expr → TermElabM (Array Expr)) (result : Expr) : TermElabM Expr := do
  let (curried, names) ← forallBoundedTelescope (← inferType fn) (some arity)
      (whnfType := true) fun ys _ => do
    unless ys.size == arity do throwError "callee arity mismatch"
    let names ← ys.mapM fun x => return (← x.fvarId!.getDecl).userName
    return (← mkLambdaFVars ys (mkAppN fn ys), names)
  let packer : ArgsPacker := ⟨#[names]⟩
  let f ← packer.uncurry #[curried]
  let type ← inferType f
  let pack (value : Expr) := do
    let args ← arguments value
    let packed ← packer.pack type.bindingDomain! 0 args
    check packed
    return packed
  if let some p ← observing? (do align rule checks f (← pack result) result) then return p
  let (payload, embed, injective) ← resultField result
  let arg ← pack payload
  let t ← inferType result
  let id ← mkAppOptM ``id #[some t]
  let inj ← mkAppOptM ``Function.injective_id #[some t]
  Direct.agree (← mkAppM rule (checks ++ #[f, arg, embed, injective, id, inj, result]))

end Direct

end CertiLean.Tactic.Certify
