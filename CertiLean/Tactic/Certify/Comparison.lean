/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.OrderPair
public import CertiLean.EndToEnd.Evaluation.TextTest
public import CertiLean.Tactic.Certify.CallArguments

/-!
# Proving source comparisons

Recover the numerical or string operands from the safe declaration. The caller and
runtime wrappers are checked in the same emitted program. The proof equates
the result with the actual Boolean, ordering or decision returned by the definition.
-/

public meta section

namespace CertiLean.Tactic.Certify

open Lean Meta Elab Compiler.LCNF CertiLean.EndToEnd CertiLean.EmitC CertiLean.CompCert.V318
open Lean.Elab.Term (TermElabM exprToSyntax)
open Concrete.Runtime.Contract (NatComparison)

namespace Comparison

/-- An optional comparison proof must close the goal without tactical
error recovery. A failed attempt leaves the existing certificate usable. -/
def proveEquation (goal : Expr) (tactic : TSyntax `tactic) : TermElabM Expr := do
  let proof ← mkFreshExprSyntheticOpaqueMVar goal
  let pending ← Term.withoutErrToSorry <| Lean.Elab.Tactic.run proof.mvarId! <|
    Lean.Elab.Tactic.withoutRecover (Lean.Elab.Tactic.evalTactic tactic)
  unless pending.isEmpty do throwError "unproved source equation"
  let result ← instantiateMVars proof
  if result.hasMVar then throwError "unresolved metavariables in the source equation"
  return result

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

/-- A comparison in this translation unit, with its checked contract slice. -/
structure Selected where
  node : Calls.ContractNode
  slice : Expr

/-- Retrieve all comparisons from one lowering. Share the program membership
proofs and include each reachable helper only once. -/
def select (ns : Name) (recording : Recording) (cs : List NatComparison) :
    TermElabM (List Selected × Term) := do
  let inline ← Direct.inlineHelpers ns
  let config := if inline then Config.lp64InlineClosure else Config.lp64
  let .ok e := evaluate config recording | throwError "could not lower the comparison"
  let i := mkConst (ns ++ `input)
  let nodes ← Calls.contractNodes e i inline
  let chosen ← cs.mapM fun c => do
    let some n := Calls.nodeAt? nodes c | throwError "no comparison wrapper"
    return n
  let input := mkCIdent (ns ++ `input)
  let program := mkApp (mkConst ``Closing.Input.program) i
  let nd ← elabClosed (ns ++ `total) (← `(($input).programCertificate.definitionNamesNodup))
  let (_, _, slices) ← Calls.contractSelection chosen program nd
  let yes ← mkEqRefl (mkConst ``Bool.true)
  let selected := chosen.map fun n =>
    Selected.mk n (mkApp2 slices (Calls.quoteComparison n.comparison) yes)
  let fs := chosen.flatMap fun n =>
    let helpers := if n.clight.fastPath.isInt then
      n.ids.scalarToInt :: (if inline then [n.ids.unbox] else []) else []
    n.dec :: n.ids.compare :: helpers
  return (selected, ← exprToSyntax (Calls.quote fs.eraseDups))

/-- Use the existing comparison contracts and their membership proofs.
Only the wrapper and helpers used by this call need a closed call graph. -/
def checked (ns : Name) (recording : Recording) (c : NatComparison) :
    TermElabM Expr := do
  let name := ns ++ `total
  let ([⟨n, proof⟩], fs) ← select ns recording [c] | throwError "expected one comparison"
  let input := mkCIdent (ns ++ `input)
  let fn := mkCIdent (ns ++ `function)
  let slice ← exprToSyntax proof
  let member ← exprToSyntax n.member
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
from injectivity. A derived order may append a final equality test.
For a derived Boolean equality, check the two branches
of the actual definition, including its dependent proof transports. -/
private def agree (spec : Name) (arg other field goal : Expr) : TermElabM Expr := do
  let some (_, lhs, rhs) := goal.eq? | throwError "expected a comparison equation"
  if ← isDefEq lhs rhs then return ← mkEqRefl lhs
  let inj ← exprToSyntax (← Retain.payloadInjection arg field)
  let a ← exprToSyntax arg
  let b ← exprToSyntax other
  let f := mkCIdent spec
  proveEquation goal (← `(tactic|
      first
      | exact decide_eq_decide.mpr (Function.Injective.eq_iff $inj)
      | cases ($a)
        cases ($b)
        exact Ordering.then_eq.symm
      | cases ($a)
        cases ($b)
        simp only [TextTest.Kind.test, $f:term]
        split
        · next h => cases eq_of_beq h; simp
        · next h => simpa using h))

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
    let answer ← if (← isDefEq result (mkConst ``Bool)) ||
        (← isDefEq result (mkConst ``Ordering)) then pure answer else do
      let (``Decidable, #[p]) := (← whnf result).getAppFnArgs
        | throwError "expected a Boolean, ordering or decision"
      pure (mkApp2 (mkConst ``Decidable.decide) p answer)
    let applied := mkApp3 lemma a b answer
    let eqn ← agree spec xs[xs.size - 2]! xs.back! a
      (← whnf (← inferType applied)).bindingDomain!
    mkLambdaFVars xs (mkApp applied eqn)
  if proof.hasMVar then throwError "unresolved metavariables in {name}"
  addTheorem name (← inferType proof) proof
    s!"The compiled test returns the Lean result of {spec} on all represented operands."

/-- Prove the complete three-way caller, including both comparison bodies. -/
private def checkedOrder (ns : Name) (recording : Recording) (signed : Bool) :
    TermElabM Expr := do
  let (smaller, equal) : NatComparison × NatComparison :=
    if signed then (.intLt, .intEq) else (.lt, .eq)
  let ([a, b], fs) ← select ns recording [smaller, equal] | throwError "expected two comparisons"
  let valid := fun (s : Selected) (mem : Term) => do
    let slice ← exprToSyntax s.slice
    let member ← exprToSyntax s.node.member
    `(⟨by decide +kernel, $mem, $slice, $member⟩)
  let input := mkCIdent (ns ++ `input)
  let fn := mkCIdent (ns ++ `function)
  let first ← valid a (← `(List.mem_append_right _ (.head _)))
  let second ← valid b (← `(List.mem_append_right _ (.tail _ (.head _))))
  let left ← exprToSyntax (Calls.quoteComparison smaller)
  let right ← exprToSyntax (Calls.quoteComparison equal)
  let ids ← exprToSyntax (Calls.quoteIdentifiers a.node.ids)
  let more ← exprToSyntax (Calls.quoteIdentifiers b.node.ids)
  let name := ns ++ `total
  let checked ← elabClosed name (← `((⟨rfl, by decide +kernel, by decide +kernel,
    $first, $second, by decide +kernel, by decide +kernel⟩ :
    OrderPair.Checked $input ((OrderPair.inspect $fn).get (by decide +kernel))
      $left $right $ids $more $fs)))
  let lemma := if signed then ``OrderPair.signed else ``OrderPair.natural
  mkAppM lemma #[checked]

/-- A less-than test followed by a branch is a candidate. The Clight
certificate checks both branches and the source equation checks their order. -/
def ordering (spec : Name) (d : Decl .impure) (recording : Recording) (result : Certified) :
    DecisionM Certified := do
  let .code (.let val (.cases _)) := d.value | return result
  let .fap target _ := val.value | return result
  let some c := NatComparison.ofSource? target | return result
  let signed ← match c with
    | .intLt => pure true
    | .lt => pure false
    | _ => return result
  let rep := if signed then TotalRepresentation.integer else .natural
  let type := mkConst (if signed then ``Int else ``Nat)
  let inputs := List.replicate (d.params.size - 2) TotalRepresentation.ignored ++ [rep, rep]
  withObjectTotal spec result "orderTotal"
    { runtime := .chosen, inputs, output := .scalar }
    (addFor spec type (checkedOrder (spec ++ `certified) recording signed))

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
  let inputs := List.replicate (d.params.size - 2) TotalRepresentation.ignored ++ [rep, rep]
  withObjectTotal spec result "comparisonTotal"
    { runtime := .chosen, inputs, output := .scalar } check (extra? := extra?)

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
