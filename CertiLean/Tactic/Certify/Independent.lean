/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.Independent
public import CertiLean.Tactic.Certify.ObjectIndexRoute
public import CertiLean.EndToEnd.Certify.Payload

/-! # Source results independent of the argument representation -/

public meta section

namespace CertiLean.Tactic.Certify

open Lean Meta Elab Compiler.LCNF CertiLean.EndToEnd CertiLean.EmitC
open Lean.Elab.Term (TermElabM)

namespace Independent

/-- Select a proof from the shape of the return. Each rule validates
the entire emitted function before using a source equation. -/
inductive Result where
  | natural (n : Nat)
  | constructor (tag : Nat)
  | byte (answer : Bool)

/-- Read the literal or nullary constructor from the last binding.
Erased returns can also lower to a boxed zero. -/
def candidate? (d : Decl .impure) : Option Result := do
  let .code body := d.value | none
  match body with
  | .let value (.return out) =>
    guard (out == value.fvarId)
    match value.value with
    | .lit (.nat n) => guard (n < 2 ^ 32) *> pure (.natural n)
    | .lit (.uint8 b) => guard (b ≤ 1) *> pure (.byte (b == 1))
    | .ctor c _ _ => guard c.isScalar *> pure (.constructor c.cidx)
    | .erased => some (.constructor 0)
    | _ => none
  | .return _ => some (.constructor 0)
  | _ => none

/-- Preserve the original binders, including indices in the result type.
The emitted C arguments are quantified independently of the Lean inputs. -/
def add (spec : Name) (hint : Result) : TermElabM KernelCost := do
  let ns := spec ++ `certified
  let name := ns ++ `total
  let input := mkCIdent (ns ++ `input)
  let fn := mkCIdent (ns ++ `function)
  let n := match hint with
    | .natural n | .constructor n => n
    | .byte b => b.toUInt8.toNat
  let word := Syntax.mkNumLit (toString n)
  let layout ← `((DirectCall.inspectIndependent $fn).get (by decide +kernel))
  let shape ← `(⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩)
  let checked ← elabClosed name (← match hint with
    | .byte b => do
      let arm ← `((DirectCall.inspectByte $fn).get (by decide +kernel))
      let answer ← if b then `(true) else `(false)
      `(DirectCall.returnsByte $input $answer ($arm).1 ($arm).2 rfl rfl rfl
        (by decide +kernel) (by decide +kernel))
    | .natural _ => `(DirectCall.returnsIndex $input $layout $word $shape rfl)
    | .constructor _ => `(DirectCall.returnsBox $input $layout $word $shape rfl
        (fun _ _ => rfl) (by decide)))
  let small ← elabClosed name (← `(show ($word : Nat) < 2 ^ 63 by decide))
  let info ← getConstInfo spec
  let source := mkConst spec (info.levelParams.map Level.param)
  let proof ← forallTelescopeReducing (← inferType source) fun xs result => do
    let val := mkAppN source xs
    let same ← mkEqRefl (mkNatLit n)
    let claim ← match hint with
      | .natural _ => do
        let some (view, inj) ← numberOf? result
          | throwError "no injective numeric view of {result}"
        let rule := if (← getLevel result) == Level.one then
          ``DirectCall.totalIndex else ``DirectCall.identifyIndex
        mkAppM rule #[checked, small, view, inj, val, same]
      | .constructor _ | .byte _ => do
        let encoding ← match hint with
          | .byte b => pure (mkApp (mkConst ``DirectCall.Encoding.byte) (toExpr b))
          | _ => mkAppM ``DirectCall.Encoding.boxed #[mkNatLit n, small]
        let certifyTag (b : Expr) := do
          let (view, unique) ← uniqueTag b n
          mkAppM ``DirectCall.identify #[checked, encoding, view, b, same, unique]
        if let some (pack, known) ← representative? val then
          mkAppM ``DirectCall.identifyImage
            #[← certifyTag known, pack, val, ← mkEqRefl val]
        else
          certifyTag val
    mkLambdaFVars xs claim
  if proof.hasMVar then throwError "unresolved metavariables in {name}"
  addTheorem name (← inferType proof) proof
    s!"Every call of the correct arity returns the word identifying the source result of {spec}."

end Independent

/-- An independent result uses no representation assumption on the arguments. -/
def independentTotal (spec root : Name) (recording : Recording) (result : Certified) :
    DecisionM Certified := do
  let some d := recording.internalized.declarations.find? (·.name == root) | return result
  let some hint := Independent.candidate? d | return result
  let ns := spec ++ `certified
  unless (← getEnv).contains (ns ++ `input) && (← getEnv).contains (ns ++ `function) do
    return result
  let output := match hint with
    | .natural _ => TotalRepresentation.taggedNat
    | .byte _ => TotalRepresentation.scalar
    | .constructor _ => TotalRepresentation.discriminant
  withObjectTotal spec result "independentTotal"
    { runtime := .every, inputs := List.replicate d.params.size .ignored, output }
    (Independent.add spec hint)

end CertiLean.Tactic.Certify
