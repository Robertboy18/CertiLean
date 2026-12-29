/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.NarrowCall
public meta import CertiLean.EndToEnd.Evaluation.NarrowCall
public import CertiLean.Tactic.Certify.Calls.OfBitVec
public meta import CertiLean.Tactic.Certify.Calls.OfBitVec
public import CertiLean.EndToEnd.Evaluation.TextMeasure
public import CertiLean.Tactic.Certify.Arithmetic
public import CertiLean.Tactic.Certify.Comparison
public import CertiLean.Tactic.Certify.NumericField
public import CertiLean.Tactic.Certify.WordCall

/-!
# Source proofs for a single call

The direct-call cases run only after any more specialized source theorem.
Each checks the compiled caller and the result of the Lean declaration.
-/

public meta section

namespace CertiLean.Tactic.Certify

open Lean Meta Elab Compiler.LCNF CertiLean.EndToEnd CertiLean.EmitC CertiLean.CompCert.V318

/-- A borrowed UTF-8 string supplies a byte or character count. -/
def measureKind? (d : Decl .impure) : Option Name := do
  let .code (.let val (.return _)) := d.value | none
  let .fap target _ := val.value | none
  if target == ``String.utf8ByteSize then return ``TextMeasure.Kind.bytes
  if target == ``String.length || target == ``String.Internal.length then
    return ``TextMeasure.Kind.characters
  none

/-- The tagged count determines the complete result through an injective view. -/
def measureTotal (spec : Name) (d : Decl .impure) (kind : Name)
    (result : Certified) : DecisionM Certified := do
  let some positions := Direct.positions? d | return result
  withObjectTotal spec result "measureTotal"
    { runtime := .chosen, inputs := [.boxedCount], output := .taggedNat } do
    let k := mkConst kind
    let entry := mkApp (mkConst ``TextMeasure.Kind.entry) k
    let callee := mkApp (mkConst ``Concrete.Runtime.Contract.Entry.fundef) entry
    let check ← Direct.checked (spec ++ `certified) d.params.size positions callee none []
    Direct.add spec d.params.size positions (mkConst ``String) fun fields result => do
      let #[x] := fields | throwError "expected a single string"
      let (view, inj) ← Direct.resultView (mkConst ``Nat) result
      Direct.agree (← mkAppM ``TextMeasure.total #[k, check, x, view, inj, result])

namespace Narrow

open Lean.Elab.Term (TermElabM exprToSyntax)
open Concrete.Runtime.Contract

/-- Check the direct call, including hidden helpers beneath the consuming conversion. -/
private def check (ns : Name) (recording : Recording) (arity : Nat) (positions : Array Nat)
    (kind : Source.ScalarKind) (op : NarrowCall.Operation) : TermElabM Expr := do
  let name := ns ++ `total
  let inline ← isDefEq (mkApp (mkConst ``Closing.Input.inlineClosure) (mkConst (ns ++ `input)))
    (mkConst ``Bool.true)
  let config := if inline then Config.lp64InlineClosure else Config.lp64
  let .ok e := evaluate config recording | throwError "could not lower the conversion"
  let unit := mkCIdent (ns ++ `input)
  let k ← exprToSyntax (Calls.quoteScalarKind kind)
  let o := mkCIdent (match op with
    | .owned => ``NarrowCall.Operation.owned
    | .borrowed => ``NarrowCall.Operation.borrowed
    | .signed => ``NarrowCall.Operation.signed
    | .integer => ``NarrowCall.Operation.integer)
  let input ← `(NarrowCall.extend $unit rfl $k $o)
  let i ← elabClosed name input
  let nodes ← Calls.ofNatNodes e i inline
  let fn := mkCIdent (ns ++ `function)
  let program := mkApp (mkConst ``Closing.Input.program) i
  let nd ← elabClosed name (← `(($input).programCertificate.definitionNamesNodup))
  let (member, slice, helpers) ← match op with
    | .owned => do
      let mkNodes ← Calls.ofBitVecNodes e i nodes
      let some n := Calls.ofBitVecNodeAt? mkNodes kind | throwError "no consuming conversion"
      let (_, slices) ← Calls.ofBitVecSelection [n] i program nd
      pure (n.member, mkApp2 slices (Calls.quoteScalarKind kind) (← mkEqRefl (mkConst ``Bool.true)),
        n.symbol :: n.ofNat.symbol :: (if inline then [n.ofNat.ids.unbox] else []))
    | .integer => do
      let intNodes ← Calls.ofIntNodes e i inline
      let some n := Calls.ofIntNodeAt? intNodes kind | throwError "no signed conversion"
      let (_, _, _, slices) ← Calls.ofIntSelection [n] program nd
      pure (n.member, mkApp2 slices (Calls.quoteScalarKind kind) (← mkEqRefl (mkConst ``Bool.true)),
        n.symbol :: n.scalarToInt64 :: (if inline then [n.ids.unbox] else []))
    | _ => do
      let signed := match op with | .signed => true | _ => false
      let some n := Calls.ofNatNodeAtSigned? nodes signed kind | throwError "no conversion"
      let (_, _, slices) ← Calls.ofNatSelection [n] program nd
      pure (n.member, mkApp3 slices (toExpr signed) (Calls.quoteScalarKind kind)
        (← mkEqRefl (mkConst ``Bool.true)), n.symbol :: (if inline then [n.ids.unbox] else []))
  let fs ← exprToSyntax (Calls.quote helpers)
  let slice ← exprToSyntax slice
  let member ← exprToSyntax member
  let a := Syntax.mkNumLit (toString arity)
  let ps ← exprToSyntax (Calls.quote positions.toList)
  elabClosed name (← `((⟨⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩,
    ⟨rfl, rfl⟩, $member, rfl, by decide +kernel, by decide +kernel, $slice⟩ :
    NarrowCall.Checked $input ((DirectCall.inspect $fn).get (by decide +kernel))
      (⟨$a, $ps, rfl, by decide +kernel, by decide +kernel⟩ : DirectCall.Slots 1) $k $o $fs)))

/-- Recover a finite bound from the original source parameter. The conversion
may be nested under several wrappers. The theorem keeps an explicit bound when the type alone does not suffice. -/
private def small? (n : Expr) : MetaM (Option Expr) := do
  for d in ← getLCtx do
    unless n.containsFVar d.fvarId do continue
    for x in ← Retain.payloads d.toExpr do
      let type ← inferType x
      unless type.isAppOfArity ``Fin 1 do continue
      let v ← mkAppM ``Fin.val #[x]
      unless ← isDefEq n v do continue
      let bound ← mkAppM ``LE.le #[type.appArg!, mkNatLit (2 ^ 63)]
      if ← isDefEq (← mkDecide bound) (mkConst ``Bool.true) then
        return some (← mkAppM ``Nat.lt_of_lt_of_le #[← mkAppM ``Fin.isLt #[x], ← mkDecideProof bound])
  return none

/-- A numerical payload and a word view of the result determine a source
theorem in the full original telescope. -/
def total (spec : Name) (recording : Recording) (d : Decl .impure)
    (kind : Source.ScalarKind) (op : NarrowCall.Operation) (result : Certified) : DecisionM Certified := do
  let some ps := Direct.positions? d | return result
  if let .usize := kind then
    let .owned := op | return result
  let integer := match op with | .integer => true | _ => false
  withObjectTotal spec result "narrowTotal"
    { runtime := .chosen, inputs := [if integer then .smallInt else .taggedNat], output := .scalar } do
    let checked ← check (spec ++ `certified) recording d.params.size ps kind op
    Direct.add spec d.params.size ps (mkConst (if integer then ``Int else ``Nat)) fun fields value => do
      let #[n] := fields | throwError "expected one numerical operand"
      let (view, inj) ← Direct.resultView (LeanScalar.row kind).leanType value
      if integer then
        withLocalDeclD `small (mkApp (mkConst ``Source.Model.IntSmall) n) fun h => do
          let proof ← Direct.agree (← mkAppM ``NarrowCall.integer #[checked, n, view, inj, value, h])
          mkLambdaFVars #[h] proof
      else
        let apply (h : Expr) := do
          if let .owned := op then
            if let .usize := kind then
              let wide ← mkAppM ``NarrowCall.sizeView #[view, inj]
              let extended := (← inferType wide).appArg!
              let proof ← mkAppM ``NarrowCall.finite #[checked, n, extended, wide, value, h]
              let eqn ← mkAppM ``USize.toNat_toUInt64 #[mkApp view value]
              return mkApp proof eqn
            Direct.agree (← mkAppM ``NarrowCall.finite #[checked, n, view, inj, value, h])
          else
            let cast := match op with
              | .signed => ``NarrowCall.Cast.signed
              | _ => ``NarrowCall.Cast.borrowed
            Direct.agree (← mkAppM ``NarrowCall.total
              #[checked, view, inj, value, ← mkAppM cast #[h]])
        if let some h ← small? n then apply h
        else withLocalDeclD `small (LeanScalar.smallNatBoundOf n) fun h => do
          mkLambdaFVars #[h] (← apply h)

end Narrow

/-- Select the family of a direct call with an available checked entry. -/
def directCallTotal (spec root : Name) (recording : Recording) (result : Certified) :
    DecisionM Certified := do
  let some d := recording.internalized.declarations.find? (·.name == root) | return result
  let ns := spec ++ `certified
  unless (← getEnv).contains (ns ++ `input) && (← getEnv).contains (ns ++ `function) do
    return result
  if let some (arg, index) := NumericFieldCall.position? d then
    return ← numericFieldTotal spec d.params.size arg index result
  let .code (.let v (.return _)) := d.value | return result
  if let some k := WordCall.kind? d then return ← WordCall.total spec k result
  if let some k := measureKind? d then return ← measureTotal spec d k result
  if let some op := NumericCall.operation? d then return ← arithmeticTotal spec recording d op result
  let result ← Comparison.fromDecl spec d recording result
  if result.total?.isSome then return result
  -- Prefer all existing proofs before a result restricted to tagged inputs.
  let .fap target _ := v.value | return result
  if let some k := Concrete.Runtime.Contract.OfBitVec.ofBitVecSource? target then
    return ← Narrow.total spec recording d k .owned result
  if let some k := Concrete.Runtime.Contract.OfNat.ofSource? target then
    return ← Narrow.total spec recording d k .borrowed result
  if let some k := Concrete.Runtime.Contract.OfNat.intOfSource? target then
    return ← Narrow.total spec recording d k .signed result
  if let some k := Concrete.Runtime.Contract.OfNat.ofIntSource? target then
    return ← Narrow.total spec recording d k .integer result
  return result

end CertiLean.Tactic.Certify
