/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.FieldResults
public import CertiLean.Tactic.Certify.ArithmeticChain
public import CertiLean.Tactic.Certify.NaturalPair

/-!
# Source certificates for arithmetic chains on fields

Check every projected object position, distinguish an optional parameter
from a literal and follow the actual operands across both calls.
-/

public meta section

namespace CertiLean.Tactic.Certify.FieldArithmeticCall

open Lean Meta Elab Compiler.LCNF CertiLean.EndToEnd CertiLean.EmitC CertiLean.CompCert.V318
open Lean.Elab.Term (TermElabM exprToSyntax)
open CertiLean.Tactic.Header
open Concrete.Runtime.Contract (NatComparison)
open CertiLean.EmitC.ArithmeticChain
open WordPathCall (localAt)
open ArithmeticChainCall (dischargeFresh)

private structure Site where
  arg : Nat
  other : Option Nat
  fields : List Nat
  literal : Bool
  later : Bool
  left : Nat
  right : Nat
  last : Nat
  reverse : Bool
  first : NatArithClight.Kind
  second : NaturalCall.Operation

/-- All getters in this prefix read one parent, with distinct field slots. -/
private def getters (arg : FVarId) : Code .impure → List (Nat × FVarId) × Code .impure
  | code@(.let v more) =>
    match v.value with
    | .oproj j x =>
      if x == arg then
        let (fs, tail) := getters arg more
        ((j, v.fvarId) :: fs, tail)
      else ([], code)
    | _ => ([], code)
  | code => ([], code)

/-- Recover the ordered inputs to the arithmetic and the final call.
The decrement must release exactly the first result. -/
private def site? (d : Decl .impure) : Option Site := do
  let .code body@(.let first _) := d.value | none
  let .oproj _ parent := first.value | none
  let arg ← d.params.findIdx? (·.fvarId == parent)
  let (gets, rest) := getters parent body
  let fields := gets.map Prod.fst
  guard (fields.Nodup && fields.length ≤ 3)
  let .let op more := rest | none
  let (lit, start) := match op.value with
    | .lit (.nat _) => (some op.fvarId, more)
    | _ => (none, rest)
  let .let first following := start | none
  let .let next rest := following | none
  let (later, tail) := match next.value with
    | .lit (.nat _) => (some next.fvarId, rest)
    | _ => (none, following)
  guard (lit.isNone || later.isNone)
  let .let last (.dec gone 1 true _ none (.return out)) := tail | none
  guard (gone == first.fvarId && out == last.fvarId)
  let .fap _ #[.fvar x, .fvar y] := first.value | none
  let .fap target #[.fvar a, .fvar b] := last.value | none
  let reverse := b == first.fvarId
  guard (reverse != (a == first.fvarId))
  let z := if reverse then a else b
  guard (later.all (· == z))
  let ids := gets.map Prod.snd
  let used := [x, y, z]
  let extra := used.find? fun u => !ids.contains u && lit != some u && later != some u
  let other ← match extra with
    | none => pure none
    | some v => do
      let j ← d.params.findIdx? (·.fvarId == v)
      guard (j != arg)
      pure (some j)
  let names := ids ++ extra.toList ++ lit.toList ++ later.toList
  guard (names.all used.contains && used.all names.contains)
  guard (names.eraseDups.length == names.length)
  let (k, _) ← Calls.natArithCall? start
  guard (Inline.NatArith.unrestricted k)
  let second ← if let some (h, _) := Calls.natArithCall? tail then do
      guard (Inline.NatArith.unrestricted h)
      pure (NaturalCall.Operation.arithmetic h)
    else do
      let c ← NatComparison.ofSource? target
      let .nat := c.domain | none
      pure (.comparison c)
  return ⟨arg, other, fields, lit.isSome, later.isSome, names.idxOf x, names.idxOf y,
    names.idxOf z, reverse, k, second⟩

private def membership (n : Nat) : TermElabM Term := do
  let mut h ← `((.head _))
  for _ in [:n] do h ← `((.tail _ $h))
  return h

/-- Give each selected word its actual operand position. The assignment
itself is a proof of membership in the list of available locals. -/
private def assignment (caller : Term) (q : Site) : TermElabM Term := do
  let vars := #[← `(a), ← `(b), ← `(c)]
  let fields := vars.extract 0 q.fields.length
  let param ← if q.other.isSome then pure vars[q.fields.length]! else `(0)
  let values ← `(($caller).values [$fields,*] $param)
  let mut words := vars.extract 0 (q.fields.length + q.other.toList.length)
  if q.literal || q.later then words := words.push (← `(($caller).constant))
  let x := words[q.left]!
  let y := words[q.right]!
  let z := words[q.last]!
  let first ← membership q.left
  let second ← membership q.right
  let third ← if q.later then `(⟨rfl, rfl⟩) else membership q.last
  `(Fields.assigned (q := $caller) (v := $values) (a := $x) (b := $y) (c := $z)
    (by decide +kernel) rfl $first $second $third)

/-- The getter prefix and every arithmetic or comparison slice are
checked against the same recorded translation unit. -/
private def checks (ns : Name) (recording : Recording) (arity : Nat) (q : Site) :
    TermElabM Expr := do
  let name := ns ++ `total
  let input := mkCIdent (ns ++ `input)
  let size := Syntax.mkNumLit (toString arity)
  let index := Syntax.mkNumLit (toString q.arg)
  let positions := q.arg :: q.other.toList
  let args ← exprToSyntax (toExpr positions)
  let n := Syntax.mkNumLit (toString positions.length)
  let slots ← `((⟨$size, $args, rfl, by decide +kernel, by decide +kernel⟩ : DirectCall.Slots $n))
  let other ← exprToSyntax (toExpr q.other)
  let indices ← exprToSyntax (toExpr q.fields)
  let literal ← exprToSyntax (toExpr q.literal)
  let later ← exprToSyntax (toExpr q.later)
  let reverse ← exprToSyntax (toExpr q.reverse)
  let caller ← `(((Fields.inspect ($input).function $index $other $indices $literal $later $reverse).get
    (by decide +kernel)))
  let (kind, fs, one, member) ← NaturalCall.select ns recording q.first
  let offset := q.fields.length + (if q.literal then 1 else 0)
  let middle ← localAt offset
  let dst ← localAt (offset + (if q.later then 2 else 1))
  let extra ← if q.literal || q.later then `(NumericField.helpers ++ CompareBranch.Literal.helpers)
    else `(NumericField.helpers)
  let (ty, tail) ← match q.second with
    | .arithmetic _ => pure (← `(Inline.ObjectBody.object), ← `(($caller).layout.tail))
    | .comparison _ => pure (← `(ScalarClight.uint8Type), ← `(($caller).layout.test))
  let guard ← if q.other.isSome then
      `(show (($caller).param.get (by decide +kernel)) ∉ ($caller).slots.map NaturalOperands.Slot.dst
        from by decide +kernel)
    else `(True.intro)
  let ready ← if q.literal then do
      let out ← localAt q.fields.length
      `(⟨⟨$out, by decide +kernel⟩, by decide +kernel⟩)
    else `(True.intro)
  let after ← if q.later then do
      let out ← localAt (offset + 1)
      `(⟨$out, by decide +kernel⟩)
    else `(True.intro)
  let checked ← `(⟨rfl, by decide +kernel, by decide +kernel, ⟨rfl, rfl⟩, rfl,
    by decide +kernel, ⟨by decide +kernel, by decide +kernel,
      ($caller).destinations $ty $tail rfl⟩, $guard, $ready, $after, by decide +kernel,
    ⟨$member, by decide +kernel, $middle⟩, by decide +kernel, by decide +kernel⟩)
  let release ← `(⟨($input).programCertificate.definitionNamesNodup,
    mem_of_lookup (Source.Claim.lookup_of_lookupKey (by decide +kernel)), by decide +kernel⟩)
  let assigned ← assignment caller q
  match q.second with
  | .arithmetic h =>
    let (op, gs, two, defined) ← NaturalCall.select ns recording h
    elabClosed name (← `(fun {B : Type} (a b c : Nat) =>
      Fields.arithmetic (i := $input) (q := $caller) (s := $slots) (B := B)
        (k := $kind) (h := $op) (fs := $fs ++ $gs ++ $extra)
        $checked $one $two rfl rfl
        ⟨⟨$defined, by decide +kernel, $dst⟩, by decide +kernel, $release, rfl⟩ $assigned))
  | .comparison c =>
    let ([⟨node, proof⟩], gs) ← Comparison.select ns recording [c]
      | throwError "expected one natural comparison"
    let slice ← exprToSyntax proof
    let defined ← exprToSyntax node.member
    let op ← exprToSyntax (Calls.quoteComparison c)
    let ids ← exprToSyntax (Calls.quoteIdentifiers node.ids)
    elabClosed name (← `(fun (a b c : Nat) =>
      Fields.comparison (i := $input) (q := $caller) (s := $slots) (k := $kind)
        (test := $op) (ids := $ids) (fs := $fs ++ $gs ++ $extra)
        $checked $one rfl ⟨rfl, ⟨by decide +kernel, $dst, $slice, $defined⟩, $release, rfl⟩
        $assigned))

/-- A Boolean comparison can also be a lawful equality on a wrapper
around the natural payload of the second argument. -/
private def agree (applied param field : Expr) (boolean : Bool) : TermElabM Expr := do
  unless boolean do return ← NaturalPairCall.agree applied param field
  let goal := (← whnf (← inferType applied)).bindingDomain!
  let some (_, lhs, rhs) := goal.eq? | throwError "expected a comparison equation"
  if ← isDefEq lhs rhs then return mkApp applied (← mkEqRefl lhs)
  let inj ← exprToSyntax (← Retain.payloadInjection param field)
  let proof ← Comparison.proveEquation goal (← `(tactic| exact Fields.booleanEqual $inj _ _))
  return mkApp applied proof

/-- Resolve field indices using the compiler layout of the actual parent.
Prove the result against the whole source application. -/
private def add (spec : Name) (arity : Nat) (recording : Recording) (q : Site) :
    TermElabM KernelCost := do
  let name := spec ++ `certified.total
  let source := mkConst spec ((← getConstInfo spec).levelParams.map Level.param)
  let lemma ← checks (spec ++ `certified) recording arity q
  let proof ← forallTelescopeReducing (← inferType source) fun xs result => do
    unless xs.size == arity do throwError "parameter lists differ"
    let mut words := #[]
    for index in q.fields do
      let field ← MeasureCall.projected xs[q.arg]! index
      words := words.push (← Direct.payload field (mkConst ``Nat))
    if let some i := q.other then words := words.push (← Direct.payload xs[i]! (mkConst ``Nat))
    let padded := words ++ #[mkNatLit 0, mkNatLit 0]
    let args := padded.extract 0 3
    let answer := mkAppN source xs
    let proof ← match q.second with
      | .arithmetic _ => do
        let (view, inj) ← Direct.resultView (mkConst ``Nat) answer
        let applied := mkAppN (mkAppN (mkApp lemma result) args) #[view, inj, answer]
        Direct.agree (← dischargeFresh (← dischargeFresh applied))
      | .comparison _ => do
        let boolean ← isDefEq result (mkConst ``Bool)
        let value ← if boolean then pure answer else do
          let (``Decidable, #[p]) := (← whnf result).getAppFnArgs
            | throwError "expected a Boolean or decision"
          pure (mkApp2 (mkConst ``Decidable.decide) p answer)
        let applied ← dischargeFresh (mkApp (mkAppN lemma args) value)
        if let some i := q.other then agree applied xs[i]! words.back! boolean
        else Direct.agree applied
    mkLambdaFVars xs proof
  if proof.hasMVar then throwError "unresolved metavariables in {name}"
  addTheorem name (← inferType proof) proof
    s!"This call returns {spec} on all jointly represented natural fields and arguments."

/-- Retain every formal position, including erased or unused parameters. -/
def total (spec : Name) (d : Decl .impure) (recording : Recording) (result : Certified) :
    DecisionM Certified := do
  let some q := site? d | return result
  let inputs := Direct.inputScope d.params.size
    ((q.arg, .naturalField) :: q.other.toList.map fun i => (i, .natural))
  let output := match q.second with
    | .arithmetic _ => TotalRepresentation.natural
    | .comparison _ => .scalar
  withObjectTotal spec result "fieldArithmeticTotal" { runtime := .chosenDigits, inputs, output }
    (add spec d.params.size recording q)

end CertiLean.Tactic.Certify.FieldArithmeticCall
