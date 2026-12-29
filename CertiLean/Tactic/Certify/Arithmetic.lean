/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.NatToInt
public meta import CertiLean.EndToEnd.Evaluation.Arithmetic
public import CertiLean.Tactic.Certify.Calls.IntArith
public import CertiLean.Tactic.Certify.Nat.ArithCalls
public import CertiLean.Tactic.Certify.Nat.ToIntCalls
public meta import CertiLean.Tactic.Certify.Nat.ToIntCalls
public import CertiLean.Tactic.Certify.CallArguments

/-!
# Direct calls to the LP64 arithmetic headers

An operation on numbers can also compute a result in a dependent type.
The proof uses the corresponding header slice at the actual call site.
-/

public meta section

namespace CertiLean.Tactic.Certify

open Lean Meta Elab Compiler.LCNF CertiLean.EndToEnd CertiLean.EmitC CertiLean.CompCert.V318
open Lean.Elab.Term (TermElabM)

namespace NumericCall

open CertiLean.Tactic.Header

/-- Source operations with library proofs for the whole numerical domain. -/
inductive Operation where
  | nat (k : NatArithClight.Kind)
  | int (k : IntArithClight.Kind)
  | toInt

/-- Select the operation from the actual tail call. -/
def operation? (d : Decl .impure) : Option Operation := do
  let .code code@(.let _ (.return _)) := d.value | none
  if (Calls.natToIntCallee? code).isSome then return .toInt
  if let some (k, _) := Calls.natArithCall? code then
    return .nat k
  let some (k, _) := Calls.intArithCall? code | none
  return .int k

/-- The arithmetic slice and the checked wrapper in the same emitted program.
Unboxing may be external, depending on the header used for this declaration. -/
def checks (ns : Name) (recording : Recording) (arity : Nat) (positions : Array Nat)
    (op : Operation) : TermElabM (Expr × Expr) := do
  let inline ← Direct.inlineHelpers ns
  let config := if inline then Config.lp64InlineClosure else Config.lp64
  let .ok e := evaluate config recording | throwError "could not lower the arithmetic call"
  let i := mkConst (ns ++ `input)
  let input := mkCIdent (ns ++ `input)
  let nd ← elabClosed (ns ++ `total) (← `(($input).programCertificate.definitionNamesNodup))
  let check (code : Inline.Code) (fn member : Expr) := do
    let unbox := LP64ClightContext.sourceIdentifier NatCompareClight.unboxName
    let helpers := code.internal.filter fun id => inline || id != unbox
    Direct.checked ns arity positions (mkApp (mkConst ``Clight.Fundef.internal) fn) member helpers
  match op with
  | .nat k =>
    let some n ← Calls.natArithNode? e i nd inline k | throwError "no natural arithmetic slice"
    let fn := mkApp (mkConst ``NatArithRun.lp64Function) (Calls.quoteKind k)
    return (← check (Inline.NatArith.code k) fn n.member, n.slice)
  | .int k =>
    let some n ← Calls.intArithNode? e i nd inline k | throwError "no integer arithmetic slice"
    let fn := mkApp (mkConst ``IntArithRun.lp64Function) (Calls.quoteIntKind k)
    let slice ← if k.builds then mkAppM ``IntArithRun.Slice.toSliceCore #[n.slice] else pure n.slice
    return (← check (Inline.IntArith.code k) fn n.member, slice)
  | .toInt =>
    let program := mkApp (mkConst ``Closing.Input.program) i
    let some n ← Calls.natToIntNode? e i program nd inline | throwError "no conversion slice"
    let helpers := LP64ClightContext.sourceIdentifier NatToIntClight.symbol ::
      (if inline then [LP64ClightContext.sourceIdentifier NatCompareClight.unboxName] else [])
    let callee := mkApp (mkConst ``Clight.Fundef.internal) (mkConst ``EmitC.NatToInt.header)
    return (← Direct.checked ns arity positions callee n.member helpers,
      mkApp n.sliced (← mkEqRefl (mkConst ``Bool.true)))

/-- Read back the arithmetic expression on the actual source arguments and
check its equation with the result of the original Lean function. -/
def add (spec : Name) (recording : Recording) (arity : Nat) (positions : Array Nat)
    (op : Operation) (name : Name := spec ++ `certified.total) : TermElabM KernelCost := do
  let (checked, slice) ← checks (spec ++ `certified) recording arity positions op
  let type := mkConst (match op with | .int _ => ``Int | _ => ``Nat)
  let target := mkConst (match op with | .nat _ => ``Nat | _ => ``Int)
  Direct.add spec arity positions type (name := name) fun fields result => do
    let (view, inj) ← Direct.resultView target result
    let applied ← match op with
      | .nat k => do
        let #[a, b] := fields | throwError "expected two natural arguments"
        if Inline.NatArith.unrestricted k then
          mkAppM ``Arithmetic.natural #[Calls.quoteKind k, checked, slice,
            ← mkEqRefl (mkConst ``Bool.true), a, b, view, inj, result]
        else
          mkAppM ``Arithmetic.guarded #[Calls.quoteKind k, checked, slice, a, b, view, inj, result]
      | .int k => do
        let args ← mkListLit type fields.toList
        mkAppM ``Arithmetic.signed #[Calls.quoteIntKind k, args, checked, slice, view, inj, result]
      | .toInt => do
        let #[a] := fields | throwError "expected one natural argument"
        mkAppM ``EmitC.NatToInt.total #[checked, slice, a, view, inj, result]
    Direct.agree applied

end NumericCall

/-- A direct arithmetic call can have extra indices or proof arguments. -/
def arithmeticTotal (spec : Name) (recording : Recording) (d : Decl .impure)
    (op : NumericCall.Operation) (result : Certified)
    (extra? : Option Name := none) : DecisionM Certified := do
  let some positions := Direct.positions? d | return result
  let inputs : List TotalRepresentation := match op with
    | .int _ => List.replicate positions.size .integer
    | .nat .shiftRight => [.natural, .shiftExponent]
    | _ => List.replicate positions.size .natural
  let output := match op with | .nat _ => TotalRepresentation.natural | _ => .integer
  withObjectTotal spec result "arithmeticTotal"
    { runtime := .chosen, inputs := Direct.inputScope d.params.size (positions.toList.zip inputs),
      output }
    (NumericCall.add spec recording d.params.size positions op (extra?.getD (spec ++ `certified.total)))
    (extra? := extra?)

end CertiLean.Tactic.Certify
