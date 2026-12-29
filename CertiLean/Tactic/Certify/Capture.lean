/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.Certify
public import CertiLean.EndToEnd.Certify.Payload
public import CertiLean.EndToEnd.Claim.ClosureLayout

/-! # Checking returned closures

Recover concrete target and capture data from the recorded declaration,
including imported programs. Only the kernel-checked layout is published.
For source-level targets, also check that applying precisely the selected
arguments yields the data carried by the original definition.
-/

public meta section
namespace CertiLean.Tactic.Certify
open Lean Meta Compiler.LCNF CertiLean.Source.Claim CertiLean.EndToEnd

namespace Capture

private partial def name? (e : Expr) : MetaM (Option Name) := do
  let e ← whnf e
  if e.isConstOf ``Name.anonymous then return some .anonymous
  if e.isAppOfArity ``Name.str 2 then
    let .lit (.strVal s) := e.appArg! | return none
    return (← name? e.appFn!.appArg!).map (.str · s)
  if e.isAppOfArity ``Name.num 2 then
    let some i ← getNatValue? e.appArg! | return none
    return (← name? e.appFn!.appArg!).map (.num · i)
  return none

private def nat? (e : Expr) : MetaM (Option Nat) := do
  let e ← whnf e
  getNatValue? e

private def decode? (answer : Expr) : MetaM (Option (Name × Nat × Array (Option Nat))) := do
  let #[name, arity, slots] := answer.getAppArgs | return none
  let some target ← name? name | return none
  let some size ← nat? arity | return none
  let some xs ← getListLit? (← reduce slots) | return none
  let mut captures := #[]
  for slot in xs do
    let v ← whnf slot
    if v.isAppOfArity ``Option.none 1 then captures := captures.push none
    else
      unless v.isAppOfArity ``Option.some 2 do return none
      let some i ← nat? v.appArg! | return none
      captures := captures.push (some i)
  return some (target, size, captures)

/-- Kernel equality on the producer's source payload. Only erased source
parameters can occupy erased slots. Unknown lifted lambdas are skipped. -/
private def equation? (producer target : Name) (captures : Array (Option Nat))
    (params : Nat) : MetaM (Option (Expr × Expr)) := do
  let value ← mkConstWithLevelParams producer
  forallBoundedTelescope (← inferType value) (some params) fun xs _ => do
    unless xs.size == params do return none
    let mut rhs ← mkConstWithFreshMVarLevels target
    for i in [:captures.size] do
      let slot := captures[i]!
      let some a := xs[slot.getD i]? | return none
      if slot.isNone && !(← isProof a) && !(← isType a) then return none
      let .forallE _ dom _ _ ← whnf (← inferType rhs) | return none
      unless ← isDefEq dom (← inferType a) do return none
      rhs := mkApp rhs a
    for lhs in ← Retain.payloads (mkAppN value xs) do
      if ← isDefEq (← inferType lhs) (← inferType rhs) then
        rhs ← instantiateMVars rhs
        if !rhs.hasMVar && (← isDefEq lhs rhs) then
          return some (← mkForallFVars xs (← mkEq lhs rhs), ← mkLambdaFVars xs (← mkEqRefl lhs))
    return none

/-- Produce a layout theorem from a counted return. Verify its source
equation separately when the target still has a Lean definition. -/
def generate (name : Name) (c : Certified) : MetaM (Array Name) := do
  if c.fragment != "counted" then return #[]
  let claim := mkConst c.refines
  let t ← inferType claim
  unless t.isAppOfArity ``EntryCountedRefines 6 do return #[]
  let p := t.getAppArgs
  let ps ← mkAppM ``Array.toList #[← mkAppM ``Signature.params #[← mkAppM ``Decl.toSignature #[p[2]!]]]
  let out ← whnf (mkApp3 (mkConst ``ClosureLayout.read?) p[5]! ps p[3]!)
  unless out.isAppOfArity ``Option.some 2 do return #[]
  let some (target, size, captures) ← decode? (← whnf out.appArg!) | return #[]
  let answer := mkApp3 (mkConst ``ClosureLayout.mk) (toExpr target)
    (mkRawNatLit size) (toExpr captures.toList)
  let eq ← mkEqRefl (← mkAppM ``Option.some #[answer])
  let proof := mkAppN (mkConst ``EntryCountedRefines.returnsClosure) (p ++ #[claim, answer, eq])
  let n := name ++ `certified.closure
  discard <| addTheorem n (← inferType proof) proof
    s!"The compiled producer {name} returns the address of the recorded fresh closure."
  let source := name ++ `certified.closureSource
  try
    let some _ := (← getEnv).find? target | return #[n]
    let some count ← nat? (← reduce (← mkAppM ``List.length #[ps])) | return #[n]
    let some (type, term) ← equation? name target captures count | return #[n]
    discard <| addTheorem source type term
      s!"The payload of {name} is the partial application of {target} to the captured arguments."
    return #[n, source]
  catch error =>
    claimFails source error
    return #[n]
end Capture
end CertiLean.Tactic.Certify
