/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.Comparison
public import CertiLean.Tactic.Certify.Contract.Nodes
public meta import CertiLean.Tactic.Certify.Contract.Nodes
public import CertiLean.Tactic.Certify.Retain

/-!
# Proving source comparisons

Recover the numerical operands from the safe declaration. The caller and
runtime wrappers are checked in the same emitted program. The proof equates
the result with the actual Boolean or decision returned by the definition.
-/

public meta section

namespace CertiLean.Tactic.Certify

open Lean Meta Elab Compiler.LCNF CertiLean.EndToEnd CertiLean.EmitC CertiLean.CompCert.V318
open Lean.Elab.Term (TermElabM exprToSyntax)
open Concrete.Runtime.Contract (NatComparison)

namespace Comparison

/-- Find a single tail call on the last two operands. The Clight check
separately validates their order, representations and calling convention. -/
def test? (d : Decl .impure) : Option NatComparison := do
  let .code (.let val (.return out)) := d.value | none
  let .fap name #[.fvar a, .fvar b] := val.value | none
  guard (out == val.fvarId && d.params.size ≥ 2)
  guard (d.params[d.params.size - 2]!.fvarId == a && d.params.back!.fvarId == b)
  NatComparison.ofSource? name

/-- Look through proof-carrying wrappers to the numerical field. -/
private def payload (x type : Expr) : MetaM Expr := do
  for e in ← Retain.payloads x do
    if ← isDefEq (← inferType e) type then return e
  throwError "no {type} payload for {x}"

/-- Use the existing comparison contracts and their membership proofs.
Only the wrapper and helpers used by this call need a closed call graph. -/
private def checked (ns : Name) (recording : Recording) (c : NatComparison) :
    TermElabM Expr := do
  let name := ns ++ `total
  let inline := (← getEnv).contains (ns ++ `inline_closure)
  let config := if inline then Config.lp64InlineClosure else Config.lp64
  let .ok e := evaluate config recording | throwError "could not lower the comparison"
  let i := mkConst (ns ++ `input)
  let nodes ← Calls.contractNodes e i inline
  let some n := Calls.nodeAt? nodes c | throwError "no comparison wrapper"
  let input := mkCIdent (ns ++ `input)
  let fn := mkCIdent (ns ++ `function)
  let program := mkApp (mkConst ``Closing.Input.program) i
  let nd ← elabClosed name (← `(($input).programCertificate.definitionNamesNodup))
  let (_, _, slices) ← Calls.contractSelection [n] program nd
  let slice ← exprToSyntax (mkApp2 slices (Calls.quoteComparison c) (← mkEqRefl (mkConst ``Bool.true)))
  let member ← exprToSyntax n.member
  let helpers := if n.clight.fastPath.isInt then
    n.ids.scalarToInt :: (if inline then [n.ids.unbox] else []) else []
  let fs ← exprToSyntax (Calls.quote (n.dec :: n.ids.compare :: helpers))
  let ce ← exprToSyntax (Calls.quoteComparison c)
  let ids ← exprToSyntax (Calls.quoteIdentifiers n.ids)
  let ok ← elabClosed name (← `((⟨⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩,
    $slice, $member, by decide +kernel, by decide +kernel⟩ :
    BinaryTest.Checked $input ((BinaryTest.inspect $fn).get (by decide +kernel)) $ce $ids $fs)))
  let check ← exprToSyntax ok
  match c.domain with
  | .int => elabClosed name (← `(BinaryTest.signed $check rfl))
  | .nat => elabClosed name (← `(BinaryTest.natural $check rfl))

/-- Use definitional equality when possible. For equality on a wrapped
value, lift equality of the payloads along the checked injection. -/
private def agree (arg field goal : Expr) : TermElabM Expr := do
  let some (_, lhs, rhs) := goal.eq? | throwError "expected a comparison equation"
  if ← isDefEq lhs rhs then return ← mkEqRefl lhs
  let inj ← exprToSyntax (← Retain.payloadInjection arg field)
  Term.withoutErrToSorry <| Term.withSynthesize do
    let proof ← Term.elabTermEnsuringType (← `(by
      apply decide_eq_decide.mpr
      exact Function.Injective.eq_iff $inj)) goal
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars proof

/-- Keep all the source binders, including indices erased by the compiler. -/
def add (spec : Name) (recording : Recording) (c : NatComparison) : TermElabM KernelCost := do
  let ns := spec ++ `certified
  let name := ns ++ `total
  let lemma ← checked ns recording c
  let info ← getConstInfo spec
  let fn := mkConst spec (info.levelParams.map Level.param)
  let type := match c.domain with
    | .nat => mkConst ``Nat
    | .int => mkConst ``Int
  let proof ← forallTelescopeReducing (← inferType fn) fun xs result => do
    unless xs.size ≥ 2 do throwError "expected two numerical operands"
    let a ← payload xs[xs.size - 2]! type
    let b ← payload xs.back! type
    let answer := mkAppN fn xs
    let answer ← if ← isDefEq result (mkConst ``Bool) then pure answer else do
      let (``Decidable, #[p]) := (← whnf result).getAppFnArgs
        | throwError "expected a Boolean or a decision"
      pure (mkApp2 (mkConst ``Decidable.decide) p answer)
    let applied := mkApp3 lemma a b answer
    let eqn ← agree xs[xs.size - 2]! a (← whnf (← inferType applied)).bindingDomain!
    mkLambdaFVars xs (mkApp applied eqn)
  if proof.hasMVar then throwError "unresolved metavariables in {name}"
  addTheorem name (← inferType proof) proof
    s!"The compiled test returns the Lean result of {spec} on all represented operands."

end Comparison

/-- Try to prove a numerical decision after more specific source theorems. -/
def comparisonTotal (spec root : Name) (recording : Recording) (result : Certified) :
    DecisionM Certified := do
  let some d := recording.internalized.declarations.find? (·.name == root) | return result
  let some c := Comparison.test? d | return result
  let ns := spec ++ `certified
  unless (← getEnv).contains (ns ++ `input) && (← getEnv).contains (ns ++ `function) do
    return result
  let rep := match c.domain with
    | .int => TotalRepresentation.integer
    | .nat => TotalRepresentation.natural
  withObjectTotal spec result "comparisonTotal"
    { runtime := .chosen, inputs := [rep, rep], output := .scalar }
    (Comparison.add spec recording c)

end CertiLean.Tactic.Certify
