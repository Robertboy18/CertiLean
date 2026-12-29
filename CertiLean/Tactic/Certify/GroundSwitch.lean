/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.GroundSwitch
public import CertiLean.Tactic.Certify.Ground
public import CertiLean.Tactic.Certify.ObjectIndexRoute
public import CertiLean.Tactic.Certify.Discharge
public meta import CertiLean.EndToEnd.Closing.Ground.Run

/-! # Static tables indexed by a source enumeration

Recover a candidate global from the recorded branch. The checked Clight
body must read that very symbol. Decode the reachable global definitions
and check the result against the source application for every constructor.
-/

public meta section
namespace CertiLean.Tactic.Certify.GroundBranches
open Lean Meta Elab Compiler.LCNF CertiLean.EndToEnd CertiLean.EmitC
open Lean.Elab.Term (TermElabM exprToSyntax)

/-- One branch, including the table lookup in the actual emitted program. -/
private def branch (ns : Name) (evaluation : Evaluation) (key : Name)
    (b : UInt8) (result : Expr) : TermElabM Expr := do
  let .ok name := groundCName evaluation key | throwError "expected a static pointer"
  let items := (evaluation.fileUnit Config.lp64InlineClosure).items
  let indices := groundIndices items name
  let fuel := groundFuel evaluation
  let some graph := ToClight.pointerGroundValue? (indices.filterMap (items[·]?)) fuel name
    | throwError "the selected static is not a ground object"
  let type ← inferType result
  let some decode ← typeDecoder? type | throwError "no reader for the result type"
  let input := mkCIdent (ns ++ `input)
  let tag ← exprToSyntax (toExpr b)
  let layout ← elabClosed (ns ++ `total)
    (← `((GroundSwitch.inspect ($input).function $tag).get (by decide +kernel)))
  let args := #[mkConst (ns ++ `input), layout, toExpr b, toExpr name]
  let checked ← checkedRecord (mkAppN (mkConst ``GroundSwitch.Checked.mk) args)
  let data ← groundValueExpr graph
  let read ← mkEqRefl (← mkAppM ``Option.some #[data])
  let agree ← mkEqRefl (← mkAppM ``Option.some #[result])
  return mkAppN (mkConst ``GroundSwitch.Checked.computes)
    (args ++ #[checked, toExpr indices, mkRawNatLit fuel, data, read, type, decode, result, agree])

private def generate (spec : Name) (recording : Recording)
    (d : Decl .impure) (body : Code .impure) : TermElabM Expr := do
  let f := mkConst spec ((← getConstInfo spec).levelParams.map Level.param)
  let .forallE _ dom _ _ ← inferType f | throwError "expected an enumeration parameter"
  let t ← whnf dom
  let .const n levels := t.getAppFn | throwError "expected an inductive type"
  let ind ← getConstInfoInduct n
  unless ind.numIndices == 0 && !ind.isUnsafe && ind.ctors.length ≤ 256 do
    throwError "expected a byte enumeration"
  let .ok evaluation := evaluate Config.lp64InlineClosure recording
    | throwError "cannot read the static data"
  let mut all? := none
  for ctor in ind.ctors.reverse do
    let ci ← getConstInfoCtor ctor
    unless ci.numFields == 0 do throwError "expected a nullary constructor"
    let x := mkAppN (mkConst ctor levels) t.getAppArgs
    let some (0, key) := casesReturn? d.params.toList ci.cidx body
      | throwError "expected a static read on this branch"
    let arm ← branch (spec ++ `certified) evaluation key ci.cidx.toUInt8 (mkApp f x)
    all? ← match all? with
      | none => pure (some arm)
      | some rest => some <$> mkAppM ``And.intro #[arm, rest]
  let some proof := all? | throwError "empty enumeration"
  return proof

/-- An exhaustive table of decoded static data. Keep the original refinement
if any arm or source equation is unsupported. -/
def total (spec : Name) (d : Decl .impure) (recording : Recording)
    (result : Certified) : DecisionM Certified := do
  if result.total?.isSome || result.fragment != "ground" then return result
  let #[param] := d.params | return result
  unless param.type.isConstOf ``UInt8 do return result
  let .code body := d.value | return result
  unless (casesReturn? d.params.toList 0 body).isSome do return result
  withObjectTotal spec result "groundSwitchTotal"
    { runtime := .preserved, inputs := [.scalar], output := .groundData } do
    let proof ← generate spec recording d body
    addTheorem (spec ++ `certified.total) (← inferType proof) proof
      s!"The static table returns the result of {spec} for every source constructor."

end CertiLean.Tactic.Certify.GroundBranches
