/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.MeasureCaller
public import CertiLean.Tactic.Certify.NaturalOperation
public import CertiLean.Tactic.Certify.WordPath

/-!
# Source correctness for operations on container lengths

The used object may be a constructor field hidden by a proof-carrying
wrapper. Read that position from its compiler layout and verify the
equation with the whole source application. The checked caller separately
identifies the external measure contract and final numerical operation.
-/

public meta section

namespace CertiLean.Tactic.Certify.MeasureCall

open Lean Meta Elab Compiler.LCNF CertiLean.EndToEnd CertiLean.EmitC CertiLean.CompCert.V318
open Lean.Elab.Term (TermElabM exprToSyntax)
open Concrete.Runtime.Contract (NatComparison)
open CertiLean.Tactic.Header
open WordPathCall (localAt)

/-- The used parameter, its optional projection, and both calls. -/
private structure Site where
  arg : Nat
  index : Option Nat
  measure : Name
  reverse : Bool
  operation : NaturalCall.Operation

/-- Source operations with the LP64 count contract checked below. -/
def supported (name : Name) : Bool :=
  [``Array.size, ``ByteArray.size, ``FloatArray.size, ``String.utf8ByteSize,
    ``String.length, ``String.Internal.length].contains name

/-- Find one measurement followed by an operation with a literal.
The complete C function must also pass the independent shape check. -/
private def site? (d : Decl .impure) : Option Site := do
  let .code code := d.value | none
  let (field, body) ← match code with
    | .let v next =>
      match v.value with
      | .oproj index x => pure (some (index, x, v.fvarId), next)
      | _ => pure (none, code)
    | _ => none
  let .let size (.let lit last) := body | none
  let .fap name args := size.value | none
  let measure := Source.canonical name
  guard (supported measure)
  let some (.fvar obj) := args.back? | none
  let (index, input) ← match field with
    | some (i, x, v) => do
      guard (obj == v)
      pure (some i, x)
    | none => pure (none, obj)
  let arg ← d.params.findIdx? (·.fvarId == input)
  let .lit (.nat _) := lit.value | none
  let .let call (.return result) := last | none
  let .fap target #[.fvar x, .fvar y] := call.value | none
  guard (result == call.fvarId)
  let reverse := x == lit.fvarId
  guard (if reverse then y == size.fvarId else x == size.fvarId && y == lit.fvarId)
  if let some (k, _) := Calls.natArithCall? last then
    guard (Inline.NatArith.unrestricted k || !reverse)
    return ⟨arg, index, measure, reverse, .arithmetic k⟩
  let test ← NatComparison.ofSource? target
  let .nat := test.domain | none
  return ⟨arg, index, measure, reverse, .comparison test⟩

/-- The source measurement selects a contract, including its representation. -/
def kind (name : Name) : TermElabM Term := do
  match name with
  | ``Array.size => `(ObjectMeasure.Kind.array)
  | ``ByteArray.size => `(ObjectMeasure.Kind.bytes)
  | ``FloatArray.size => `(ObjectMeasure.Kind.floats)
  | ``String.utf8ByteSize => `(ObjectMeasure.Kind.text .bytes)
  | ``String.length | ``String.Internal.length => `(ObjectMeasure.Kind.text .characters)
  | _ => throwError "unsupported measure"

/-- Specialize the checked program to the actual optional getter,
measurement, literal and final call. -/
private def checks (outer : Name) (recording : Recording) (q : Site)
    (wrapper : Option NaturalCall.Forward) : TermElabM Expr := do
  let name := outer ++ `total
  let ns := wrapper.elim outer fun w => outer ++ `callee ++ w.worker
  let input := mkCIdent (ns ++ `input)
  let fn ← `(($input).function)
  let arg := Syntax.mkNumLit (toString q.arg)
  let index ← exprToSyntax (toExpr q.index)
  let reverse ← exprToSyntax (toExpr q.reverse)
  let k ← kind q.measure
  let caller ← `(((ObjectMeasure.inspect $fn $arg $index $reverse).get (by decide +kernel)))
  let path ← if q.index.isSome then
      `(⟨rfl, by decide +kernel, List.mem_append_right _ (.head _)⟩)
    else `(True.intro)
  let offset := if q.index.isSome then 1 else 0
  let count ← localAt offset
  let lit ← localAt (offset + 1)
  let dst ← localAt (offset + 2)
  let checked ← `(⟨rfl, by decide +kernel, by decide +kernel,
    ⟨$path, by decide +kernel, $count,
      mem_of_lookup (Source.Claim.lookup_of_lookupKey (by decide +kernel))⟩,
    by decide +kernel, $lit, by decide +kernel, by decide +kernel, by decide +kernel⟩)
  match q.operation with
  | .comparison c =>
    let ([⟨node, proof⟩], _) ← Comparison.select ns recording [c]
      | throwError "expected one comparison"
    let slice ← exprToSyntax proof
    let member ← exprToSyntax node.member
    let ce ← exprToSyntax (Calls.quoteComparison c)
    let ids ← exprToSyntax (Calls.quoteIdentifiers node.ids)
    if let some w := wrapper then
      let (root, layout, slots, ok) ← w.checks outer
      return ← elabClosed name (← `(ObjectMeasure.forward (i := $root) (j := $input)
        (outer := $layout) (s := $slots) (l := $caller) (k := $k) (c := $ce) (ids := $ids)
        $checked rfl ⟨by decide +kernel, $dst, $slice, $member⟩ rfl rfl $ok))
    elabClosed name (← `(ObjectMeasure.comparison (i := $input) (l := $caller)
      (k := $k) (c := $ce) (ids := $ids) $checked rfl
      ⟨by decide +kernel, $dst, $slice, $member⟩))
  | .arithmetic op =>
    let (operation, helpers, slice, member) ← NaturalCall.select ns recording op
    let allowed ← if Inline.NatArith.unrestricted op then `(Or.inl rfl) else `(Or.inr rfl)
    if let some w := wrapper then
      let (root, layout, slots, ok) ← w.checks outer
      return ← elabClosed name (← `(fun {B : Type} =>
        ObjectMeasure.forwardArithmetic (i := $root) (j := $input) (outer := $layout)
          (s := $slots) (l := $caller) (k := $k) (op := $operation) (fs := $helpers) (B := B)
          $checked $slice $member (by decide +kernel) $dst $allowed rfl rfl $ok))
    elabClosed name (← `(fun {B : Type} =>
      ObjectMeasure.arithmetic (i := $input) (l := $caller) (k := $k) (op := $operation)
        (fs := $helpers) (B := B) $checked $slice $member (by decide +kernel) $dst $allowed))

/-- Recover the field through any number of transparent runtime wrappers.
The compiler slot is an object position, excluding scalars and proofs. -/
def projected (x : Expr) (index : Nat) : MetaM Expr := do
  for v in ← Retain.payloads x do
    let type ← whnf (← inferType v)
    let some n := type.getAppFn.constName? | continue
    let some (.inductInfo info) := (← getEnv).find? n | continue
    if info.numIndices != 0 || (← hasTrivialStructure? n).isSome then continue
    let [ctor] := info.ctors | continue
    return .proj n (← NumericFieldCall.sourceField ctor index) v
  throwError "no object field at position {index}"

/-- Keep scalar arrays and strings as source values. A pointer array
contributes precisely its size, even for elements in larger universes. -/
def data (measure : Name) (x : Expr) : MetaM Expr := do
  if measure == ``Array.size then
    for a in ← Retain.payloads x do
      if (← whnf (← inferType a)).isAppOf ``Array then return ← mkAppM ``Array.size #[a]
    throwError "expected an array payload"
  let type := match measure with
    | ``ByteArray.size => ``ByteArray
    | ``FloatArray.size => ``FloatArray
    | _ => ``String
  Direct.payload x (mkConst type)

/-- A decision transported across an equivalence has the same answer byte. -/
private def agree (spec : Name) (applied : Expr) : TermElabM Expr := do
  let goal := (← whnf (← inferType applied)).bindingDomain!
  let some (_, lhs, rhs) := goal.eq? | throwError "expected a source equation"
  if ← isDefEq lhs rhs then return mkApp applied (← mkEqRefl lhs)
  let f := mkCIdent spec
  let proof ← Comparison.proveEquation goal (← `(tactic|
    simp only [$f:term, ObjectMeasure.decideLift, Bool.decide_eq_true] <;> rfl))
  return mkApp applied proof

/-- The theorem keeps the source telescope, including erased parameters. -/
private def add (spec : Name) (arity : Nat) (recording : Recording) (q : Site)
    (wrapper : Option NaturalCall.Forward) :
    TermElabM KernelCost := do
  let name := spec ++ `certified.total
  let source := mkConst spec ((← getConstInfo spec).levelParams.map Level.param)
  let lemma ← checks (spec ++ `certified) recording q wrapper
  let proof ← forallTelescopeReducing (← inferType source) fun xs result => do
    unless xs.size == arity do throwError "parameter lists differ"
    let x := xs[wrapper.elim q.arg (·.index)]!
    let arg ← data q.measure (← q.index.elim (pure x) fun i => projected x i)
    let answer := mkAppN source xs
    let applied ← match q.operation with
      | .arithmetic _ => do
        let (view, inj) ← Direct.resultView (mkConst ``Nat) answer
        pure (mkAppN lemma #[result, arg, view, inj, answer])
      | .comparison _ => do
        if ← isDefEq result (mkConst ``Bool) then pure (mkApp2 lemma arg answer)
        else
          let (``Decidable, #[p]) := (← whnf result).getAppFnArgs
            | throwError "expected a Boolean or decision"
          pure (mkApp2 lemma arg (mkApp2 (mkConst ``Decidable.decide) p answer))
    mkLambdaFVars xs (← agree spec applied)
  if proof.hasMVar then throwError "unresolved metavariables in {name}"
  addTheorem name (← inferType proof) proof
    s!"The compiled operation on a measured count returns the Lean result of {spec}."

/-- Measure an argument or selected constructor field before the final
natural comparison or arithmetic operation. -/
def total (spec : Name) (d : Decl .impure) (recording : Recording) (result : Certified)
    (wrapper : Option NaturalCall.Forward := none) : DecisionM Certified := do
  let some q := site? d | return result
  let output := match q.operation with
    | .arithmetic _ => TotalRepresentation.natural
    | .comparison _ => .scalar
  let (arity, arg) := wrapper.elim (d.params.size, q.arg) fun w => (w.arity, w.index)
  withObjectTotal spec result "measureOperationTotal"
    { runtime := .chosen, inputs := Direct.inputScope arity [(arg, .boxedCount)], output }
    (add spec arity recording q wrapper)

end CertiLean.Tactic.Certify.MeasureCall
