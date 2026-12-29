/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.TagPair
public import CertiLean.Tactic.Certify.Comparison
public import CertiLean.Tactic.Certify.SiblingTests
public import CertiLean.Tactic.Certify.Construction.Inputs
import all CertiLean.Tactic.Certify.SiblingTests
import all CertiLean.Tactic.Certify.TagCases

/-! # Joint constructor tests and numeric payload equality

Enumerate the source constructors of both arguments. The LCNF branch
suggests the numeric slots and the callee contract. The complete Clight
body is checked again at those tags, including the reported projections,
and the leaf result must agree with the original source equation.
-/

public meta section
namespace CertiLean.Tactic.Certify.TagPairs
open Lean Meta Elab Compiler.LCNF CertiLean.EndToEnd CertiLean.EmitC CertiLean.CompCert.V318
open Lean.Elab.Term (TermElabM exprToSyntax)
open Concrete.Runtime.Contract (NatComparison)

private inductive Leaf where
  | literal (answer : Bool)
  | field (first second : Nat) (signed : Bool)

private def leaf? (x y : FVarId) : Code .impure → Option Leaf
  | .let l (.return result) => do
    let .lit (.uint8 b) := l.value | none
    guard (l.fvarId == result && b < 2)
    return .literal (b == 1)
  | .let l (.let r (.let call (.return result))) => do
    let .oproj a u := l.value | none
    let .oproj b v := r.value | none
    let .fap name #[.fvar left, .fvar right] := call.value | none
    guard (x == u && y == v && a < 255 && b < 255 && l.fvarId == left &&
      r.fvarId == right && call.fvarId == result)
    let op ← NatComparison.ofSource? name
    match op with
    | .eq => return .field a b false
    | .intEq => return .field a b true
    | _ => none
  | _ => none

/-- Require a comparison somewhere in the tree. Pure tag tables use
the separate route that needs no numeric runtime contract. -/
private def plan? (d : Decl .impure) : Option (Cases .impure × List Bool) := do
  let #[x, y] := d.params | none
  let .code (.cases outer) := d.value | none
  guard (outer.discr == x.fvarId && EmitC.Direct.isObjectType x.type &&
    EmitC.Direct.isObjectType y.type && !x.type.isVoid && !y.type.isVoid)
  let mut signs := []
  for alt in outer.alts do
    let .cases inner := alt.getCode | none
    guard (inner.discr == y.fvarId)
    for arm in inner.alts do
      let leaf ← leaf? outer.discr inner.discr arm.getCode
      if let .field _ _ signed := leaf then signs := signed :: signs
  guard (!signs.isEmpty)
  return (outer, signs.eraseDups)

/-- Build a candidate projection from a checked optional parse. The kernel
checks its presence without unfolding the whole linked program in MetaM. -/
private def get (type value : Expr) : MetaM Expr := do
  return mkApp3 (mkConst ``Option.get [.zero]) type value (← mkEqRefl (mkConst ``Bool.true))

private def checks (input : Expr) (a b : Nat) (helpers : Expr) : MetaM (Expr × Expr) := do
  let fn := mkApp (mkConst ``Closing.Input.function) input
  let left := toExpr a.toUInt8
  let right := toExpr b.toUInt8
  let l ← get (mkConst ``TagPair.Layout) (mkApp3 (mkConst ``TagPair.inspect) fn left right)
  let ctor := mkAppN (mkConst ``TagPair.Checked.mk) #[input, l, left, right, helpers]
  let ok ← forallTelescope (← inferType ctor) fun fields _ => do
    let parts ← fields.mapM fun field => do
      let goal ← inferType field
      if goal.isAppOf ``TagPair.Arm.Valid then
        return ← checkedRecord (mkAppN (mkConst ``TagPair.Arm.Valid.mk) goal.getAppArgs)
      dischargeChecks goal
    return mkAppN ctor parts
  return (l, ok)

private def localVar (fn dst type : Expr) : MetaM Expr :=
  checkedRecord (mkApp3 (mkConst ``TagPair.variableOf) fn dst type)

private def columnCheck (input layout col : Expr) (selected : Comparison.Selected) :
    MetaM Expr := do
  let fn := mkApp (mkConst ``Closing.Input.function) input
  let ctor := mkApp3 (mkConst ``TagPair.CheckedColumn.mk) input layout col
  forallTelescope (← inferType ctor) fun fields _ => do
    let parts ← fields.mapM fun field => do
      let goal ← inferType field
      if goal.isAppOf ``NumberSlots.Valid then
        let #[_, arg, slots] := goal.getAppArgs | throwError "missing slot list"
        return ← checkedRecord (mkApp3 (mkConst ``TagPair.one) fn arg slots.getAppArgs[1]!)
      if goal.isAppOf ``FieldEquality.Valid then
        let test := mkApp (mkConst ``FieldEquality.Column.test) col
        let operation := mkApp (mkConst ``FieldEquality.operation)
          (mkApp (mkConst ``FieldEquality.Column.kind) col)
        let dec := mkAppN (mkConst ``CompareBranch.Valid.mk)
          #[mkApp (mkConst ``Closing.Input.program) input, fn, test, operation,
            Calls.quoteIdentifiers selected.node.ids]
        let free ← dischargeChecks (← whnf (← inferType dec)).bindingDomain!
        let dst := mkApp (mkConst ``CompareBranch.Test.dst) test
        let mem ← localVar fn dst (mkConst ``ScalarClight.uint8Type)
        return mkApp4 dec free mem selected.slice selected.node.member
      dischargeChecks goal
    return mkAppN ctor parts

private def payload (a : Nat) (ctor : Name) (fields : Array Expr) (ty : Expr) :
    TermElabM (Expr × Expr) := do
  let (_, j) ← Construction.objectSlot ctor a
  let some arg := fields[j]? | throwError "missing source field"
  let value ← Direct.payload arg ty
  return (arg, value)

/-- Compare exactly the selected fields. Impure slot indices may differ
from source field indices in the presence of erased or unboxed fields. -/
private def data (input layout : Expr) (selected : Comparison.Selected)
    (a b : Nat) (signed : Bool) (left right : Name) (xs ys : Array Expr) :
    TermElabM (Expr × Expr × Expr) := do
  let kind := mkConst (if signed then ``NumericField.Kind.integer else ``NumericField.Kind.natural)
  let column ← get (mkConst ``FieldEquality.Column)
    (mkAppN (mkConst ``TagPair.column) #[layout, mkRawNatLit a, mkRawNatLit b, kind,
      Calls.quote selected.node.dec, Calls.quoteIdentifiers selected.node.ids])
  let check ← columnCheck input layout column selected
  let ty := mkConst (if signed then ``Int else ``Nat)
  let (arg, u) ← payload a left xs ty
  let (_, v) ← payload b right ys ty
  let (_, inj) ← Direct.resultView ty arg
  return (mkApp3 (mkConst ``FieldEquality.Item.mk) column u v, check, inj)

private def agreement (goal : Expr) (rule : Name) (inj item : Expr) : TermElabM Expr := do
  let f := mkCIdent rule
  let view ← exprToSyntax inj
  let x ← exprToSyntax item.getAppArgs[1]!
  let y ← exprToSyntax item.getAppArgs[2]!
  Term.withoutErrToSorry <| Term.elabTermAndSynthesize (← `(by
    apply Bool.eq_iff_iff.mpr
    simp only [FieldEquality.Item.same_iff, decide_eq_true_eq, $f:term, beq_iff_eq]
    first
    | exact Iff.rfl
    | exact Function.Injective.eq_iff $view
    | exact (beq_iff_eq (a := $x) (b := $y)).symm)) goal

private def generate (spec : Name) (recording : Recording) (outer : Cases .impure)
    (signs : List Bool) : TermElabM Expr := do
  let ns := spec ++ `certified
  let ops := signs.map fun s => if s then NatComparison.intEq else .eq
  let (choices, ids) ← Comparison.select ns recording ops
  let helpers ← elabClosed (ns ++ `total) ids
  let input := mkConst (ns ++ `input)
  let f := mkConst spec ((← getConstInfo spec).levelParams.map Level.param)
  let .forallE _ dom rest _ ← whnf (← inferType f) | throwError "expected two inputs"
  SiblingTests.constructors dom fun left a head => do
    unless a < 256 do throwError "constructor tag is not a byte"
    let _ ← TagCases.layout outer left a
    let some (.cases inner) := selectAlt? a outer.alts.toList | throwError "missing second test"
    forallTelescope (← inferType head) fun xs _ => do
      let u := mkAppN head xs
      let .forallE _ other _ _ ← whnf (rest.instantiate1 u) | throwError "missing second argument"
      mkLambdaFVars xs (← SiblingTests.constructors other fun right b next => do
        unless b < 256 do throwError "constructor tag is not a byte"
        let _ ← TagCases.layout inner right b
        let some branch := selectAlt? b inner.alts.toList | throwError "missing alternative"
        let some leaf := leaf? outer.discr inner.discr branch | throwError "unknown arm"
        let (layout, checked) ← checks input a b helpers
        forallTelescope (← inferType next) fun ys _ => do
          let applied := mkApp2 f u (mkAppN next ys)
          let result ← whnf (← inferType applied)
          let (answer, rule) ← if result.isConstOf ``Bool then pure (applied, spec) else do
            let (``Decidable, #[prop]) := result.getAppFnArgs | throwError "expected a decision"
            pure (mkApp2 (mkConst ``Decidable.decide) prop applied, left ++ `injEq)
          match leaf with
          | .literal val =>
            let dst ← get (mkConst ``Clight.Ident)
              (mkApp (mkConst ``TagPair.destination?) layout)
            let lemma ← mkAppM ``TagPair.literal #[checked, dst, toExpr val, answer]
            let arm ← dischargeChecks (← whnf (← inferType lemma)).bindingDomain!
            let fn := mkApp (mkConst ``Closing.Input.function) input
            let mem ← localVar fn dst (mkConst ``ScalarClight.uint8Type)
            mkLambdaFVars ys (mkApp3 lemma arm mem (← mkEqRefl (toExpr val)))
          | .field x y signed =>
            let some selected := choices[signs.idxOf signed]? | throwError "no contract"
            let (item, known, inj) ← data input layout selected x y signed left right xs ys
            let lemma ← mkAppM ``TagPair.numeric #[checked, item, known, answer]
            let eqn ← agreement (← whnf (← inferType lemma)).bindingDomain! rule inj item
            mkLambdaFVars ys (mkApp lemma eqn))

/-- Add the checked result of a tag and numeric field comparison. -/
def total (spec : Name) (d : Decl .impure) (recording : Recording) (result : Certified) :
    DecisionM Certified := do
  if result.total?.isSome || result.fragment != "contract" then return result
  let some (outer, signs) := plan? d | return result
  -- The source equality step unfolds the definition. A module import
  -- may expose only its type, in which case keep the checked refinement.
  if (← getConstInfo spec).value?.isNone then return result
  withObjectTotal spec result "tagPairTotal"
      { runtime := .chosen, inputs := [.tagNumeric, .tagNumeric], output := .scalar } do
    let proof ← generate spec recording outer signs
    addTheorem (spec ++ `certified.total) (← inferType proof) proof
      s!"On the observed constructor tags, {spec} returns its source decision. Projected \
        numeric operands must be present at the actual slots. The two inputs may alias."

end CertiLean.Tactic.Certify.TagPairs
