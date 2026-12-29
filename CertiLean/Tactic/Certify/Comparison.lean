/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.TextTest
public import CertiLean.Tactic.Certify.CallArguments

/-!
# Proving source comparisons

Recover the numerical or string operands from the safe declaration. The caller and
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
private def target? (d : Decl .impure) : Option Name := do
  let .code (.let val (.return out)) := d.value | none
  let .fap name #[.fvar a, .fvar b] := val.value | none
  guard (out == val.fvarId && d.params.size ≥ 2)
  guard (d.params[d.params.size - 2]!.fvarId == a && d.params.back!.fvarId == b)
  return name

/-- Recognize the natural or integer operation of a numerical comparison. -/
def test? (d : Decl .impure) : Option NatComparison :=
  (target? d).bind NatComparison.ofSource?

/-- Use the existing comparison contracts and their membership proofs.
Only the wrapper and helpers used by this call need a closed call graph. -/
def checked (ns : Name) (recording : Recording) (c : NatComparison) :
    TermElabM Expr := do
  let name := ns ++ `total
  let inline ← Direct.inlineHelpers ns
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

/-- Check both the complete wrapper and the external declaration in
the actual program. The runtime rule is selected by the proved lookup. -/
def checkedText (ns : Name) (kind : Name) : TermElabM Expr := do
  let input := mkCIdent (ns ++ `input)
  let fn := mkCIdent (ns ++ `function)
  let k := mkCIdent kind
  elabClosed (ns ++ `total) (← `(TextTest.total $input
    ((BinaryTest.inspect $fn).get (by decide +kernel)) $k
    ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel)))

/-- Use definitional equality when possible. A decision can also follow
from injectivity. For a derived Boolean equality, check the two branches
of the actual definition, including its dependent proof transports. -/
private def agree (spec : Name) (arg other field goal : Expr) : TermElabM Expr := do
  let some (_, lhs, rhs) := goal.eq? | throwError "expected a comparison equation"
  if ← isDefEq lhs rhs then return ← mkEqRefl lhs
  let inj ← exprToSyntax (← Retain.payloadInjection arg field)
  let a ← exprToSyntax arg
  let b ← exprToSyntax other
  let f := mkCIdent spec
  Term.withoutErrToSorry <| Term.withSynthesize do
    let proof ← Term.elabTermEnsuringType (← `(by
      first
      | exact decide_eq_decide.mpr (Function.Injective.eq_iff $inj)
      | cases ($a)
        cases ($b)
        simp only [TextTest.Kind.test, $f:term]
        split
        · next h => cases eq_of_beq h; simp
        · next h => simpa using h)) goal
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars proof

/-- Keep all the source binders, including indices erased by the compiler. -/
private def addFor (spec : Name) (type : Expr) (checkedTest : TermElabM Expr)
    (name : Name := spec ++ `certified.total) : TermElabM KernelCost := do
  let lemma ← checkedTest
  let info ← getConstInfo spec
  let fn := mkConst spec (info.levelParams.map Level.param)
  let proof ← forallTelescopeReducing (← inferType fn) fun xs result => do
    unless xs.size ≥ 2 do throwError "expected two operands"
    let a ← Direct.payload xs[xs.size - 2]! type
    let b ← Direct.payload xs.back! type
    let answer := mkAppN fn xs
    let answer ← if ← isDefEq result (mkConst ``Bool) then pure answer else do
      let (``Decidable, #[p]) := (← whnf result).getAppFnArgs
        | throwError "expected a Boolean or a decision"
      pure (mkApp2 (mkConst ``Decidable.decide) p answer)
    let applied := mkApp3 lemma a b answer
    let eqn ← agree spec xs[xs.size - 2]! xs.back! a
      (← whnf (← inferType applied)).bindingDomain!
    mkLambdaFVars xs (mkApp applied eqn)
  if proof.hasMVar then throwError "unresolved metavariables in {name}"
  addTheorem name (← inferType proof) proof
    s!"The compiled test returns the Lean result of {spec} on all represented operands."

/-- The numerical representation is determined by the registered operation. -/
def add (spec : Name) (recording : Recording) (c : NatComparison)
    (name : Name := spec ++ `certified.total) : TermElabM KernelCost :=
  let type := match c.domain with
    | .int => mkConst ``Int
    | .nat => mkConst ``Nat
  addFor spec type (checked (spec ++ `certified) recording c) name

/-- Prove the Boolean result from the actual target. Callers with the declaration
in hand can use it directly, without searching the recording again. -/
def fromDecl (spec : Name) (d : Decl .impure) (recording : Recording) (result : Certified)
    (extra? : Option Name := none) : DecisionM Certified := do
  let (rep, check) ← if let some c := test? d then
      let rep := match c.domain with
        | .int => TotalRepresentation.integer
        | .nat => TotalRepresentation.natural
      pure (rep, add spec recording c (extra?.getD (spec ++ `certified.total)))
    else do
      if extra?.isSome then return result
      let some target := target? d | return result
      let k ← if target == ``String.decEq then pure ``TextTest.Kind.eq
        else if target == ``String.decidableLT then pure ``TextTest.Kind.lt
        else return result
      pure (TotalRepresentation.stringObject,
        addFor spec (mkConst ``String) (checkedText (spec ++ `certified) k))
  withObjectTotal spec result "comparisonTotal"
    { runtime := .chosen, inputs := [rep, rep], output := .scalar } check (extra? := extra?)

end Comparison

/-- Try a numerical or string comparison on the final two operands. -/
def comparisonTotal (spec root : Name) (recording : Recording) (result : Certified) :
    DecisionM Certified := do
  let some d := recording.internalized.declarations.find? (·.name == root) | return result
  let ns := spec ++ `certified
  unless (← getEnv).contains (ns ++ `input) && (← getEnv).contains (ns ++ `function) do
    return result
  Comparison.fromDecl spec d recording result

end CertiLean.Tactic.Certify
