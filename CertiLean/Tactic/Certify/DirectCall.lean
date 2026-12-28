/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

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

/-- Select the family of a direct call with an available checked entry. -/
def directCallTotal (spec root : Name) (recording : Recording) (result : Certified) :
    DecisionM Certified := do
  let some d := recording.internalized.declarations.find? (·.name == root) | return result
  let ns := spec ++ `certified
  unless (← getEnv).contains (ns ++ `input) && (← getEnv).contains (ns ++ `function) do
    return result
  if let some (arg, index) := NumericFieldCall.position? d then
    return ← numericFieldTotal spec d.params.size arg index result
  let .code (.let _ (.return _)) := d.value | return result
  if let some k := WordCall.kind? d then return ← WordCall.total spec k result
  if let some k := measureKind? d then return ← measureTotal spec d k result
  if let some op := NumericCall.operation? d then return ← arithmeticTotal spec recording d op result
  Comparison.fromDecl spec d recording result

end CertiLean.Tactic.Certify
