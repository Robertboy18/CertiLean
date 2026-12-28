/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.TargetWord.Initializer
public import CertiLean.Tactic.Certify.Counted.CellCalls
public import CertiLean.Tactic.Certify.Answers
public import CertiLean.Tactic.Certify.RunCheck

/-! # Certifying calls on the target word width during initialization

Use the checked bodies, their function map and their actual Clight call
sites. The replay uses the width of the emitted code even when Lean's
own platform constant is opaque to the kernel.
-/

public meta section

namespace CertiLean.Tactic.Certify.TargetWord

open Lean Meta
open CertiLean.EndToEnd CertiLean.EndToEnd.CellReplay

/-- Both sides are computed from the checked file. The proof checks the
entire set of word names, including the absence of unused call sites. -/
private def byReduction (fn : Expr) : MetaM Expr := do
  let .forallE _ test _ _ ← inferType fn | throwError "missing header check"
  let some (_, left, _) := test.eq? | throwError "expected a header equation"
  mkApp fn <$> mkEqRefl left

/-- Specialize the checked initializer proof to word calls. The first
eight table arguments are the extern specification and the four membership
and entry checks. The remaining ones give the layout and function map. -/
def moduleProof (input members base scalar ids need : Expr) (tables : Array Expr)
    (fields closures nested : Bool) (globals checked callees values typed : Expr)
    (entry : Array Expr) : MetaM Expr := do
  let functions := tables[9]!
  let links ← byReduction (mkApp (mkConst ``SizeWord.checked) functions)
  let bodies := if nested then mkApp callees (mkRawNatLit 0) else callees
  let proof := mkAppN (mkConst ``SizeWord.initialized)
    (#[input, members, base, scalar, ids, need, RunCheck.trueRefl] ++
      tables.extract 0 8 ++ #[toExpr fields] ++ tables.extract 8 tables.size ++
      #[globals, toExpr closures, toExpr nested, checked, bodies, values, typed] ++ entry ++ #[links])
  byReduction proof

/-- The proof uses the reader's code pointers. A first-order body has
no pointer premise. A non-applying initializer can be lifted by one layer
when another cell requires the runtime for closure applications. -/
def atCodes (refinement externs asked codes : Expr) (pointer? : Option Expr)
    (lift : Bool) : MetaM Expr := do
  let runtime ← Answers.runtime
  let contracts ← runtime.asking externs asked
  forallBoundedTelescope (← inferType refinement) (some 2) fun vars _ => do
    let claim := mkAppN refinement (vars ++ #[runtime.base, contracts, codes])
    let .forallE _ premise _ _ ← inferType claim | throwError "missing code pointers"
    let points ← forallBoundedTelescope premise (some 1) fun args target => do
      let step ← match pointer? with
      | some checked => pure checked
      | none => mkAbsurd target args[0]! (mkConst ``Bool.false_ne_true)
      mkLambdaFVars args step
    let step := mkApp claim points
    mkLambdaFVars vars (← if lift then mkAppM ``CellBuilder.oneLayer #[step] else pure step)

end CertiLean.Tactic.Certify.TargetWord
