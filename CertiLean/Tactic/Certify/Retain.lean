/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Evaluation.Retain
public import CertiLean.Tactic.Certify.ObjectIndexRoute

/-!
# Source equations of retaining wrappers

The lowered code selects a parameter. Compare that parameter with the
safe application, unwrapping structures with one data field as needed.
The generated theorem checks the entire function and all its external
calls. The source equation and the injectivity of each observation are
independent of the generated code.
-/

public meta section

namespace CertiLean.Tactic.Certify

open Lean Meta Elab Compiler.LCNF CertiLean.EndToEnd CertiLean.EmitC CertiLean.CompCert.V318
open Lean.Elab.Term (TermElabM)

namespace Retain

/-- Recognize a single increment of an argument and a return of the same
argument. Parameter positions include the slots for erased arguments. -/
def parameter? (d : Decl .impure) : Option (Nat × Bool) := do
  let .code (.inc a 1 check false (.return b)) := d.value | none
  guard (a == b)
  let i ← d.params.findIdx? (·.fvarId == a)
  guard (EmitC.Direct.isObjectType d.params[i]!.type)
  return (i, check)

/-- A structure wrapper with one data field. Do not descend through
recursive data or fields whose types depend on the wrapped value. -/
private def field? (x : Expr) : MetaM (Option Expr) := do
  let type ← whnf (← inferType x)
  let some n := type.getAppFn.constName? | return none
  let env ← getEnv
  unless isStructure env n do return none
  let info ← getConstInfoInduct n
  if info.isRec then return none
  let fields ← (getStructureFields env n).mapM (mkProjection x)
  let #[f] ← fields.filterM fun e => return !(← isProof e) | return none
  return some f

/-- Payload candidates stop at the first repeated structure. Acyclic
wrappers may be nested arbitrarily deeply. -/
partial def payloads (x : Expr) (seen : NameSet := {}) : MetaM (Array Expr) := do
  let some n := (← whnf (← inferType x)).getAppFn.constName? | return #[x]
  if seen.contains n then return #[x]
  let some next ← field? x | return #[x]
  return #[x] ++ (← payloads next (seen.insert n))

/-- Check that the observed projection distinguishes all outputs. -/
private def injective (view : Expr) (identity : Bool) : TermElabM Expr := do
  let type ← mkAppM ``Function.Injective #[view]
  let term ← if identity then `(fun _ _ h => h) else
    `(by
      intro a b h
      cases a
      cases b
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

/-- Derive the source payload equation from the fully applied safe
definition. The input projections are generated from the parameter alone. -/
private def agreement (checked arg value : Expr) : TermElabM Expr := do
  let input ← payloads arg
  withLocalDeclD `y (← inferType value) fun y => do
    for out in ← payloads y do
      if (← inferType out).containsFVar y.fvarId! then break
      let actual := out.replaceFVar y value
      for field in input do
        if ← isDefEq (← inferType field) (← inferType actual) <&&> isDefEq actual field then
          let inj ← payloadInjection y out
          let view ← mkLambdaFVars #[y] out
          return ← mkAppM ``Keep.total #[checked, field, view, inj, value, ← mkEqRefl field]
    throwError "no common payload for the retained parameter and the Lean result"

/-- Add the total theorem, keeping the exact binders of the Lean source. -/
def add (spec : Name) (arity index : Nat) (check : Bool) : TermElabM KernelCost := do
  let ns := spec ++ `certified
  let name := ns ++ `total
  let input := mkCIdent (ns ++ `input)
  let fn := mkCIdent (ns ++ `function)
  let i := Syntax.mkNumLit (toString index)
  let test ← if check then `(true) else `(false)
  let checked ← elabClosed name (← `(Keep.returns $input
    ((Keep.inspect $fn $i $test).get (by decide +kernel))
    ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  let info ← getConstInfo spec
  let fn := mkConst spec (info.levelParams.map Level.param)
  let proof ← forallTelescope (← inferType fn) fun xs _ => do
    unless xs.size == arity do throwError "parameter lists differ"
    let value := mkAppN fn xs
    mkLambdaFVars xs (← agreement checked xs[index]! value)
  if proof.hasMVar then throwError "unresolved metavariables in {name}"
  addTheorem name (← inferType proof) proof
    s!"The compiled function returns the object representing {spec} and retains it once."

end Retain

/-- Add a source theorem when the remaining argument is passed straight
through. A more specific total theorem always takes precedence. -/
def retainTotal (spec root : Name) (recording : Recording) (result : Certified) :
    DecisionM Certified := do
  let some d := recording.internalized.declarations.find? (·.name == root) | return result
  let some (i, check) := Retain.parameter? d | return result
  let ns := spec ++ `certified
  unless (← getEnv).contains (ns ++ `input) && (← getEnv).contains (ns ++ `function) do
    return result
  withObjectTotal spec result "retainTotal"
    { runtime := .dispatcher, inputs := [.retainedWord], output := .retainedWord }
    (Retain.add spec d.params.size i check)

end CertiLean.Tactic.Certify
