/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.NarrowCall
public meta import CertiLean.EndToEnd.Evaluation.NarrowCall
public import CertiLean.Tactic.Certify.Calls.OfBitVec
public meta import CertiLean.Tactic.Certify.Calls.OfBitVec
public import CertiLean.EndToEnd.Evaluation.TextMeasure
public import CertiLean.Tactic.Certify.Arithmetic
public import CertiLean.Tactic.Certify.Comparison
public import CertiLean.Tactic.Certify.CompareTree
public import CertiLean.Tactic.Certify.CompareField
public import CertiLean.Tactic.Certify.NaturalOperation
public import CertiLean.Tactic.Certify.MeasureReturn
public import CertiLean.Tactic.Certify.MeasuredFields
public import CertiLean.Tactic.Certify.StoredOperand
public import CertiLean.Tactic.Certify.NaturalPair
public import CertiLean.Tactic.Certify.ArithmeticChain
public import CertiLean.Tactic.Certify.LiteralOperands
public import CertiLean.Tactic.Certify.ArithmeticFields
public import CertiLean.Tactic.Certify.ArithmeticTriple
public import CertiLean.Tactic.Certify.FieldEquality
public import CertiLean.Tactic.Certify.SelectNumber
public import CertiLean.Tactic.Certify.NumericField
public import CertiLean.Tactic.Certify.WordCall
public import CertiLean.Tactic.Certify.PlatformWord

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
  let inputs := Direct.inputScope d.params.size (positions.toList.map (·, .boxedCount))
  withObjectTotal spec result "measureTotal"
    { runtime := .chosen, inputs, output := .taggedNat } do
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
    (kind : Source.ScalarKind) (op : NarrowCall.Operation) : TermElabM (Expr × Option Expr) := do
  let name := ns ++ `total
  let inline ← Direct.inlineHelpers ns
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
  let ok ← elabClosed name (← `((⟨⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩,
    ⟨rfl, rfl⟩, $member, rfl, by decide +kernel, by decide +kernel, $slice⟩ :
    NarrowCall.Checked $input ((DirectCall.inspect $fn).get (by decide +kernel))
      (⟨$a, $ps, rfl, by decide +kernel, by decide +kernel⟩ : DirectCall.Slots 1) $k $o $fs)))

  match op with
  | .signed | .integer =>
    let helper ← elabClosed name (← `((by rfl : NarrowCall.HasBig ($input).program $k)))
    return (ok, some helper)
  | .borrowed =>
    let helper ← if inline then
      elabClosed name (← `((⟨.inl rfl, rfl⟩ : NarrowCall.HasUnsigned ($input).program $k)))
    else
      elabClosed name (← `((⟨.inr rfl, rfl⟩ : NarrowCall.HasUnsigned ($input).program $k)))
    return (ok, some helper)
  | .owned => return (ok, none)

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
  let integer := match op with | .integer => true | _ => false
  let repr := match op with
    | .signed | .borrowed => TotalRepresentation.natural
    | .integer => .integer
    | _ => .taggedNat
  let inputs := Direct.inputScope d.params.size (ps.toList.map (·, repr))
  withObjectTotal spec result "narrowTotal"
    { runtime := .chosen, inputs, output := .scalar } do
    let (checked, helper?) ← check (spec ++ `certified) recording d.params.size ps kind op
    Direct.add spec d.params.size ps (mkConst (if integer then ``Int else ``Nat)) fun fields value => do
      let #[n] := fields | throwError "expected one numerical operand"
      let (view, inj) ← Direct.resultView (LeanScalar.row kind).leanType value
      let (bits, inj) ← if let .usize := kind then do
          let wide ← mkAppM ``NarrowCall.sizeView #[view, inj]
          pure ((← inferType wide).appArg!, wide)
        else pure (view, inj)
      if let some helper := helper? then
        let proof ← if let .borrowed := op then
            mkAppM ``NarrowCall.unsigned #[checked, helper, n, bits, inj, value]
          else do
            let source ← mkAppM (if integer then ``NarrowCall.SourceNumber.integer
              else ``NarrowCall.SourceNumber.natural) #[n]
            mkAppM ``NarrowCall.signed #[checked, helper, source, bits, inj, value]
        let convert := mkApp3 (mkConst ``Header.Inline.OfNat.word_of_int)
          (Calls.quoteScalarKind kind) (mkApp bits value) n
        if let .usize := kind then
          -- A platform word is an LP64 word only under the explicit target equation.
          let width ← mkEq (mkConst ``System.Platform.numBits) (mkRawNatLit 64)
          return ← withLocalDeclD `width width fun h => do
            let eqn ← mkAppM (if integer then ``Header.Inline.OfNat.isize_ofInt
              else ``Header.Inline.OfNat.usize_ofNat) #[h, n]
            mkLambdaFVars #[h] (mkApp proof (if integer then mkApp convert eqn else eqn))
        if integer then return mkApp proof (← Direct.agree convert)
        Direct.agree proof
      else
        let apply (h : Expr) := do
          let proof ← mkAppM ``NarrowCall.finite #[checked, n, bits, inj, value, h]
          if let .usize := kind then
            return mkApp proof (← mkAppM ``USize.toNat_toUInt64 #[mkApp view value])
          Direct.agree proof
        if let some h ← small? n then apply h
        else withLocalDeclD `small (LeanScalar.smallNatBoundOf n) fun h => do
          mkLambdaFVars #[h] (← apply h)

end Narrow

/-- A forwarding wrapper selects exactly one parameter, possibly after
erased arguments. The worker must itself have a single formal parameter. -/
private def forwardedTest (spec : Name) (d : Decl .impure) (recording : Recording)
    (result : Certified) : DecisionM Certified := do
  let some (.fap target _) := Direct.returned? d | return result
  let some #[index] := Direct.positions? d | return result
  let some worker := recording.internalized.declarations.find? (·.name == target) | return result
  unless worker.params.size == 1 do return result
  let wrapper : NaturalCall.Forward := ⟨target, d.params.size, index⟩
  let result ← NaturalCall.total spec worker recording result (some wrapper)
  if result.total?.isSome then return result
  let result ← MeasureCall.total spec worker recording result (some wrapper)
  if result.total?.isSome then return result
  MeasureReturn.total spec worker result (some wrapper)

/-- Select the family of a direct call with an available checked entry. -/
def directCallTotal (spec root : Name) (recording : Recording) (result : Certified) :
    DecisionM Certified := do
  let some d := recording.internalized.declarations.find? (·.name == root) | return result
  let ns := spec ++ `certified
  unless (← getEnv).contains (ns ++ `input) && (← getEnv).contains (ns ++ `function) do
    return result
  if let some (arg, index) := NumericFieldCall.position? d then
    return ← numericFieldTotal spec d.params.size arg index result
  let result ← TripleCall.total spec d recording result
  if result.total?.isSome then return result
  let result ← FieldArithmeticCall.total spec d recording result
  if result.total?.isSome then return result
  let result ← LiteralCall.total spec d recording result
  if result.total?.isSome then return result
  unless (measureKind? d).isSome do
    let measured ← MeasureReturn.total spec d result
    if measured.total?.isSome then return measured
  let .code (.let v (.return _)) := d.value | do
    let result ← PlatformWord.total spec recording d result
    if result.total?.isSome then return result
    let result ← Comparison.ordering spec d recording result
    if result.total?.isSome then return result
    let result ← Comparison.tree spec d recording result
    if result.total?.isSome then return result
    let result ← Comparison.field spec d recording result
    if result.total?.isSome then return result
    let result ← NaturalCall.total spec d recording result
    if result.total?.isSome then return result
    let result ← MeasureCall.total spec d recording result
    if result.total?.isSome then return result
    let result ← MeasuredFields.total spec d recording result
    if result.total?.isSome then return result
    let result ← StoredOperandCall.total spec d recording result
    if result.total?.isSome then return result
    let result ← NaturalPairCall.total spec d recording result
    if result.total?.isSome then return result
    let result ← ArithmeticChainCall.total spec d recording result
    if result.total?.isSome then return result
    let result ← EqualityCall.total spec d recording result
    if result.total?.isSome then return result
    return ← Selection.total spec d recording result
  if let some k := WordCall.kind? d then
    let some #[index] := Direct.positions? d | return result
    return ← WordCall.total spec k result d.params.size index
  if let some k := measureKind? d then return ← measureTotal spec d k result
  if let some op := NumericCall.operation? d then return ← arithmeticTotal spec recording d op result
  let result ← Comparison.fromDecl spec d recording result
  if result.total?.isSome then return result
  -- Prefer all existing proofs before the dedicated conversion rule.
  let .fap target _ := v.value | return result
  if let some k := Concrete.Runtime.Contract.OfBitVec.ofBitVecSource? target then
    return ← Narrow.total spec recording d k .owned result
  if let some k := Concrete.Runtime.Contract.OfNat.ofSource? target then
    return ← Narrow.total spec recording d k .borrowed result
  if let some k := Concrete.Runtime.Contract.OfNat.intOfSource? target then
    return ← Narrow.total spec recording d k .signed result
  if let some k := Concrete.Runtime.Contract.OfNat.ofIntSource? target then
    return ← Narrow.total spec recording d k .integer result
  let result ← EqualityCall.total spec d recording result
  if result.total?.isSome then return result
  let result ← forwardedTest spec d recording result
  if result.total?.isSome then return result
  let result ← Selection.total spec d recording result
  if result.total?.isSome then return result
  PlatformWord.total spec recording d result

/-- A dispatcher proof for small tagged arguments remains useful even when the
same body also admits arbitrary natural or signed operands at the MPZ runtime.
Keep both claims, and spend no extra proof effort on unbounded arguments. -/
def widerNumericTotal (spec root : Name) (recording : Recording) (result : Certified) :
    DecisionM Certified := do
  let some scope := result.totalScope? | return result
  unless scope.inputs.any (fun rep => rep matches
      .natToInt | .restrictedNatToInt | .smallInt | .additiveInt | .taggedNat) do return result
  let some d := recording.internalized.declarations.find? (·.name == root) | return result
  let ns := spec ++ `certified
  unless (← getEnv).contains (ns ++ `input) && (← getEnv).contains (ns ++ `function) do
    return result
  let extra := some (ns ++ `total_numbers)
  if let some op := NumericCall.operation? d then
    return ← arithmeticTotal spec recording d op result extra
  Comparison.fromDecl spec d recording result extra

end CertiLean.Tactic.Certify
