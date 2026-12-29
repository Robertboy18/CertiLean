/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import Lean

/-! # Injective projections through proof-carrying wrappers -/

public meta section

namespace CertiLean.Tactic.Certify

open Lean Meta Elab
open Lean.Elab.Term (TermElabM)

namespace Retain

/-- Select the sole data field of a nonrecursive wrapper. The kernel
also permits projections from single-constructor inductives with no
indices. The injection check rejects dependent projections. -/
private def field? (x : Expr) : MetaM (Option Expr) := do
  let type ← whnf (← inferType x)
  let some n := type.getAppFn.constName? | return none
  let env ← getEnv
  let some (.inductInfo info) := env.find? n | return none
  if info.isRec || info.numIndices != 0 then return none
  let [ctor] := info.ctors | return none
  let fields ← if isStructure env n then
    (getStructureFields env n).mapM (mkProjection x)
  else do
    let c ← getConstInfoCtor ctor
    pure ((Array.range c.numFields).map fun i => Expr.proj n i x)
  let #[f] ← fields.filterM fun e => return !(← isProof e) | return none
  return some f

/-- Payload candidates stop at the first repeated instantiated type.
A wrapper may occur again with a different payload. -/
partial def payloads (x : Expr) (seen : NameSet := {}) : MetaM (Array Expr) := do
  go x []
where
  go (x : Expr) (visited : List Expr) : MetaM (Array Expr) := do
    let type ← whnf (← inferType x)
    let some n := type.getAppFn.constName? | return #[x]
    if seen.contains n || visited.contains type then return #[x]
    let some next ← field? x | return #[x]
    return #[x] ++ (← go next (type :: visited))

/-- Check that the observed projection distinguishes all outputs. -/
private def injective (view : Expr) (identity : Bool) : TermElabM Expr := do
  let type ← mkAppM ``Function.Injective #[view]
  let term ← if identity then `(fun _ _ h => h) else do
    -- Use the kernel eliminator even when the type defines a custom
    -- cases tactic that opens a quotient and discards its abstraction.
    let .forallE _ dom _ _ ← whnf (← inferType view) | throwError "expected a projection"
    let some n := (← whnf dom).getAppFn.constName? | throwError "expected a wrapper"
    let casesOn := mkIdent (n ++ `casesOn)
    `(by
      intro a b h
      cases a using $casesOn
      cases b using $casesOn
      cases h
      rfl)
  Term.withoutErrToSorry <| Term.withSynthesize do
    let proof ← Term.elabTermEnsuringType term type
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars proof

/-- Certify the whole observation by composing one projection at a time.
In particular an equality on a nested numerical field can be lifted back to
an equality on the original, possibly indexed, structure. -/
def payloadInjection (x field : Expr) : TermElabM Expr := do
  let mut inj? : Option Expr := none
  for out in ← payloads x do
    if out == field then
      if let some inj := inj? then return inj
      return ← injective (← mkLambdaFVars #[x] x) true
    let some next ← field? out | break
    if (← inferType next).containsFVar x.fvarId! then break
    let inj ← withLocalDeclD `z (← inferType out) fun z => do
      let step ← mkLambdaFVars #[z] (next.replace fun e => if e == out then some z else none)
      injective step false
    inj? ← match inj? with
      | none => pure (some inj)
      | some prev => some <$> mkAppM ``Function.Injective.comp #[inj, prev]
  throwError "no injective projection from {x} to {field}"

end Retain

/-- Recover the entire source result through a natural-valued field.
Check injectivity on the original type before asking the readback proof
to verify the payload returned by the program. -/
def numberOf? (type : Expr) : TermElabM (Option (Expr × Expr)) := do
  withLocalDeclD `y type fun y => do
    for field in ← Retain.payloads y do
      unless ← isDefEq (← inferType field) (mkConst ``Nat) do continue
      let some proof ← observing? (Retain.payloadInjection y field) | return none
      return some (← mkLambdaFVars #[y] field, proof)
    return none

namespace Direct

/-- Look through proof-carrying wrappers to the unique runtime payload. -/
def payload (x type : Expr) : MetaM Expr := do
  for e in ← Retain.payloads x do
    if ← isDefEq (← inferType e) type then return e
  throwError "no {type} payload for {x}"

/-- The chosen payload determines the entire result. It may be nested
beneath more than one structure, as for positions and finite numbers. -/
def resultView (type value : Expr) : TermElabM (Expr × Expr) := do
  withLocalDeclD `y (← inferType value) fun y => do
    let field ← payload y type
    let view ← mkLambdaFVars #[y] field
    return (view, ← Retain.payloadInjection y field)

end Direct

end CertiLean.Tactic.Certify
