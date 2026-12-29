/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.Partial
public import CertiLean.Tactic.Certify.CallArguments
public import CertiLean.Tactic.Certify.Fresh
public import CertiLean.Tactic.Certify.Discharge
meta import Lean.Meta.ArgsPacker

/-! # Returning a source-level function

Derive the closure representation from the Clight body. Reconstruct the
application of its resolved target at the source level and check equality
with the complete result, including any surrounding structure.
-/

public meta section

namespace CertiLean.Tactic.Certify
open Lean Meta Elab Compiler.LCNF CertiLean.EndToEnd CertiLean.EmitC
open Lean.Elab.Term (TermElabM exprToSyntax)

namespace ReturnClosure

/-- Synthesize the layout and arity checks from the emitted program.
Assemble the raw equalities before the single final kernel check. -/
private def checked (ns : Name) (d : Decl .impure) (ps : Array Nat)
    (flags : Array Bool) (target : Name) (arity : Nat) : TermElabM Expr := do
  let input := mkCIdent (ns ++ `input)
  let present := (Array.range d.params.size).filter fun i => !d.params[i]!.type.isVoid
  let a := Syntax.mkNumLit (toString present.size)
  let n := Syntax.mkNumLit (toString arity)
  let positions ← exprToSyntax (Calls.quote (ps.toList.map (fun i => present.idxOf i)))
  let erased ← exprToSyntax (Calls.quote flags.toList)
  let t ← exprToSyntax (toExpr target)
  let c ← `((Partial.inspect $input).get (by decide +kernel))
  let goal ← elabClosed (ns ++ `total) (← `(Partial.Ready $input ($c).1 ($c).2.1
    $n ($c).2.2 $t $erased ⟨$a, $positions, rfl, by decide, by decide⟩))
  let ctor := mkAppN (mkConst ``Partial.Ready.mk) goal.getAppArgs
  let h ← checkedRecord (mkAppN (mkConst ``Partial.Checked.mk) (goal.getAppArgs.extract 0 5))
  checkedRecord (mkApp ctor h) fun field => field.isAppOf ``DirectCall.Slots.Matches

/-- Bundle the live arguments and any proofs depending on them.
A proof contributes no word to the encoding. The dependent telescope
ensures, for example, that a transitivity proof remains attached to
the comparison function it describes. -/
private def bundle (xs : Array Expr) (value : Expr) : MetaM (Expr × Expr) := do
  if xs.isEmpty then return (.lam `x (mkConst ``Unit) value .default, mkConst ``Unit.unit)
  let names ← xs.mapM fun x => return (← x.fvarId!.getDecl).userName
  let packer : ArgsPacker := ⟨#[names]⟩
  let f ← packer.uncurry #[← mkLambdaFVars xs value]
  let arg ← packer.pack (← inferType f).bindingDomain! 0 xs
  check arg
  return (f, arg)

/-- Recover erased parameters only if they are types or proofs. The
Clight checks compare every live parameter with its actual C operand. -/
def applyTarget (xs : Array Expr) (target : Name) (ps : Array Nat) (flags : Array Bool) :
    TermElabM (Expr × Array Expr) := do
  unless ps.size == flags.count false do throwError "wrong number of fixed operands"
  let mut rhs ← mkConstWithFreshMVarLevels target
  let mut j := 0
  let mut bound := #[]
  let mut used := #[]
  for erase in flags, i in [:flags.size] do
    let .forallE _ domain _ _ ← whnf (← inferType rhs) | throwError "wrong target arity"
    if erase then
      -- Type parameters can be interleaved differently in an instance
      -- and its constructor. Prefer the original slot, then search by type.
      let some x ← (#[i] ++ Array.range xs.size).findSomeM? (fun k => do
        let some x := xs[k]? | return none
        if used.contains x || ps.contains k then return none
        let t ← inferType x
        unless (← isProp t) || (← isTypeFormerType t) do return none
        unless ← isDefEq t domain do return none
        return some x) | throwError "no erased parameter of type {domain}"
      used := used.push x
      let t ← inferType x
      if bound.any (fun y : Expr => t.containsFVar y.fvarId!) then bound := bound.push x
      rhs := mkApp rhs x
    else
      let x := xs[ps[j]!]!
      bound := bound.push x
      rhs := mkApp rhs (← Fresh.align x domain)
      j := j + 1
  return (rhs, bound)

/-- Compare the recovered application with the entire source result. -/
private def source (ok fn : Expr) (xs : Array Expr) (target : Name)
    (ps : Array Nat) (flags : Array Bool) : TermElabM Expr := do
  let (rhs, bound) ← applyTarget xs target ps flags
  let result := mkAppN fn xs
  let (view, inj) ← Direct.resultView (← inferType rhs) result
  let (f, a) ← bundle bound (← instantiateMVars rhs)
  Direct.agree (← mkAppM ``Partial.total #[ok, f, a, view, inj, result])

/-- Check the source equation in the original telescope. -/
def add (spec : Name) (d : Decl .impure) (target : Name)
    (arity : Nat) (ps : Array Nat) (flags : Array Bool) : TermElabM KernelCost := do
  let name := spec ++ `certified.total
  let ok ← checked (spec ++ `certified) d ps flags target arity
  let fn ← mkConstWithLevelParams spec
  let proof ← forallBoundedTelescope (← inferType fn) (some d.params.size) fun xs _ => do
    unless xs.size == d.params.size do throwError "parameter lists differ"
    mkLambdaFVars xs (← source ok fn xs target ps flags)
  let proof ← instantiateMVars proof
  if proof.hasMVar then throwError "unresolved metavariables in {name}"
  addTheorem name (← inferType proof) proof
    s!"Each call to {spec} returns the closure for {target} applied to exactly its fixed arguments."

end ReturnClosure

/-- Try a returned partial application whose entry retains a source definition. -/
def partialTotal (spec root : Name) (recording : Recording) (result : Certified) :
    DecisionM Certified := do
  let some d := recording.internalized.declarations.find? (·.name == root) | return result
  let some (.pap target args) := Direct.returned? d | return result
  let env ← getEnv
  let ns := spec ++ `certified
  unless env.contains target && env.contains (ns ++ `input) do return result
  let flags := args.map fun | .erased => true | _ => false
  let live := args.filter fun | .erased => false | _ => true
  let some ps := Direct.parameterSlots? d live | return result
  let .ok functions := Resolve.resolveFunctionTable recording.emitEnvironment
      recording.internalized.declarations recording.otherModuleDeclarations | return result
  let some info := functions.lookup target | return result
  let inputs := (List.range d.params.size).map fun j =>
    if ps.contains j then TotalRepresentation.captured else .ignored
  withObjectTotal spec result "partialTotal"
    { runtime := .dispatcher, inputs, output := .closureResult }
    (ReturnClosure.add spec d target info.signature.params.size ps flags)

end CertiLean.Tactic.Certify
