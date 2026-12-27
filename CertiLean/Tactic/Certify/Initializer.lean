/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Array.Module
public import CertiLean.Tactic.Certify.Counted.Read
public import CertiLean.Tactic.Certify.Once.InitObjectNested

/-! # Checking an initializer as the entry point of a private module -/

public meta section

namespace CertiLean.Tactic.Certify.Once

open Lean Meta Elab
open CertiLean.EndToEnd

/-- The namespace of the new claims is local to the reader. The module's call targets
still use the actual emitted name of its initializer. Use the array module for a primitive
array call or the counted read module for an initializer with a table of warm cells. -/
def certifyInitializer (f : Name) (evaluation : Evaluation) (recording : Recording)
    (recordE evaluationE validE checksE : Expr) (j : Nat) (helpers : List Nat := [])
    (inline : Bool := false) (array : Bool := false) : TermElabM (Expr × Name × Nat) := do
  let some init := evaluation.definitions[j]? | throwError "missing initializer"
  let hooks : Module.Hooks := ⟨(addDefinition · · · ·), ((·.heartbeats) <$> addTheorem · · · ·)⟩
  let (bits, bitsEq) ← Quote.unquoteSourceIdentifiers (← getConstInfo evaluationE.constName).value!
  let ns := f ++ `certified
  let ctx : Module.Context := {
    f, evaluation, members := j :: helpers, recordE, evaluationE, validE, checksE,
    evaluationBits := bits, evaluationBitsEq := bitsEq }
  let inputE := mkConst (ns ++ `input)
  addDefinition inputE.constName (mkConst ``Closing.Input)
    (← callsInputOf recordE evaluationE validE checksE j inline)
    s!"The input of the once initializer `{init.declaration.name}`."
  for (name, accessor) in [(`program, ``Closing.Input.program), (`code, ``Closing.Input.code),
      (`function, ``Closing.Input.function), (`declaration, ``Closing.Input.declaration)] do
    let e := mkApp (mkConst accessor) inputE
    addDefinition (ns ++ name) (← inferType e) e
      s!"The {name} of the once initializer `{init.declaration.name}`."
  let ready ← Module.addLineReady hooks ctx init.declaration.name (ns ++ `ready) inputE
  let costs ← if array then do
      let (costs, _, _, _) ← ArrayModule.certify hooks ctx (entryName? := some init.declaration.name)
      pure costs
    else CountedRead.certify hooks ctx recording (some init.declaration.name)
  return (inputE, ns ++ `refines, costs.foldl (· + ·.2) ready)

/-- Reconstruct a checked object read at its own initializer function. The kernel verifies
both the once header and the lookup of the supplied function. -/
def objectReadAt (input letE : Expr) (read : Read) (fn : Expr) : MetaM Expr := do
  let p ← readProofs input letE read
  let mkRead := mkConst ``Closing.Input.ObjectColdRead.mk
  let fields := #[input, letE, toExpr read.name, toExpr read.surface, p.slot, p.cell, p.init, fn,
    p.checked, p.surfaceEmission, p.slotLowering, ← objectDefinedE input read]
  return mkApp (mkAppN mkRead fields) (← Place.evaluatedE (← nextBinder mkRead fields))

end CertiLean.Tactic.Certify.Once
