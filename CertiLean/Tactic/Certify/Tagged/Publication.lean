/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Closing.Tagged.Forward
public import CertiLean.Tactic.Certify.Initializer

/-! # Composing the checked tagged initializer, forwarding module and reader -/

public meta section

namespace CertiLean.Tactic.Certify.Once

open Lean Meta Elab
open CertiLean.EndToEnd

/-- The helper returns the value of a cell whose own initializer computes a tagged word. -/
def addTaggedPublication (root : Name) (evaluation : Evaluation) (recordE evaluationE validE
    checksE : Expr) (parts : Array Expr) (init helper : Expr) (refined : Name)
    (body : Lean.Compiler.LCNF.Code .impure) (i n : Nat) : TermElabM KernelCost := do
  let some (read, letE, _, tail) ← headObjectRead? evaluation.functions body
      (mkApp (mkConst ``Closing.Input.code) helper)
    | throwError "no object cell in helper"
  let p ← readProofs helper letE read
  let scope := root ++ `literal
  let (fn, _, _, cost) ← intInitRefines read.name scope ``Config.lp64InlineClosure evaluation i recordE
    evaluationE validE checksE p.type n
  let mut computes := mkConst (scope ++ `certified ++ `computes)
  if let .forallE _ unit _ _ ← inferType computes then
    if unit.isConstOf ``Unit then computes := mkApp computes (mkConst ``Unit.unit)
  let inner ← objectReadAt helper letE read fn
  let head := mkConst ``Closing.TaggedPublication.of_checked
  let mut args := #[parts[0]!, parts[5]!, parts[6]!, parts[7]!, mkNatLit n, init, helper,
    inner, tail]
  for _ in [0:14] do
    args := args.push (← Place.evaluatedE (← nextBinder head args))
  args := args ++ #[mkConst refined, mkConst (root ++ `refines)]
  let proof := mkAppN head (args ++ #[← mkDecideProof (← nextBinder head args), computes])
  let claim ← addTheorem (root ++ `refines_published_tagged) (← inferType proof) proof
    s!"From program entry the initializer of `{read.name}` computes the tagged word of {n}. \
      The forwarding initializer reads that word after publication. After both stores and \
      releases the reader runs at the published value."
  return { claim with heartbeats := cost.heartbeats + claim.heartbeats }

end CertiLean.Tactic.Certify.Once
