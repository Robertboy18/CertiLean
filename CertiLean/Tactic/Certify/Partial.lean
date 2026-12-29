/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.Forwarder
public import CertiLean.Tactic.Certify.CallArguments
public import CertiLean.Tactic.Certify.Fresh
public import CertiLean.Tactic.Certify.Discharge
meta import Lean.Meta.ArgsPacker

/-! # Returning a source-level function

Derive the closure representation from the Clight body. Reconstruct the
application of its resolved target at the source level or check that the
entry forwards the captured function unchanged. Compare the complete
source result, including any surrounding structure.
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

/-- Adapt the captured operation to the live argument representation of
the result. The argument projections depend only on types. Result
projections must distinguish every possible source result. -/
private def through (f out : Expr) (fuel : Nat) : TermElabM (Expr × Expr × Expr) := do
  let ft ← whnf (← inferType f)
  if ← isDefEq ft out then
    return (f, ← mkAppOptM ``id #[some out], ← mkAppOptM ``Function.injective_id #[some out])
  for value in ← Retain.payloads f do
    let actual ← inferType value
    if let some p ← observing? (withLocalDeclD `y out fun y => Direct.resultView actual y) then
      return (value, p.1, p.2)
  match fuel, ft, ← whnf out with
  | k + 1, .forallE _ domain _ _, .forallE name ty body bi =>
    withLocalDecl name bi ty fun x => do
      let arg ← Direct.payload x domain
      let (fx, px, faithful) ← through (mkApp f arg) (body.instantiate1 x) k
      let inj ← mkAppM ``Partial.Forwarder.observe
        #[← mkLambdaFVars #[x] px, ← mkLambdaFVars #[x] faithful]
      let view := (← inferType inj).appArg!
      return (← mkLambdaFVars #[x] fx, view, inj)
  | _, _, _ => throwError "the live fields of the two functions differ"

/-- A lifted eta expansion has one captured function. Check its application in
the emitted entry even when Lean gives that entry no source declaration. -/
private def forwarded (ns : Name) (ok fn : Expr) (xs : Array Expr) (index arity : Nat) :
    TermElabM Expr := do
  let input := mkCIdent (ns ++ `input)
  let n := Syntax.mkNumLit (toString (arity - 1))
  let df ← `(((Partial.inspect $input).get (by decide +kernel)).2.1)
  let pair ← `((Partial.Forwarder.candidate $df).get (by decide +kernel))
  let goal ← elabClosed (ns ++ `total) (← `(Partial.Forwarder.Checked $input $df
    ⟨$n, by decide, by decide⟩ ($pair).1 ($pair).2))
  let checked ← checkedRecord (mkAppN (mkConst ``Partial.Forwarder.Checked.mk) goal.getAppArgs)
    fun field => field.isAppOf ``DirectCall.Layout.Matches || field.isAppOf ``DirectCall.Slots.Matches
  let result := mkAppN fn xs
  withLocalDeclD `r (← inferType result) fun r => do
    for f in ← Retain.payloads xs[index]! do
      unless (← whnf (← inferType f)).isForall do continue
      for out in ← Retain.payloads r do
        let ty ← whnf (← inferType out)
        unless ty.isForall do continue
        let (g, view, inj) ← through f ty (arity - 1)
        let full ← mkLambdaFVars #[r] (mkApp view out)
        let one ← mkAppM ``Function.Injective.comp #[inj, ← Retain.payloadInjection r out]
        let proof ← mkAppM ``Partial.Forwarder.total #[checked, ok, g, full, one, result]
        -- The source can mark a transparent instance irreducible for elaboration.
        -- The kernel must still check the equation by conversion.
        return ← withTransparency .all <| Direct.agree proof
    throwError "the captured argument or the result has no function field"

/-- Only try the forwarding theorem when the lifted body applies its
first parameter to every remaining argument in order. -/
def forwards (d : Decl .impure) : Bool := Id.run do
  let some (.fvar fn args) := Direct.returned? d | return false
  return Direct.parameterSlots? d (#[.fvar fn] ++ args) == some (Array.range d.params.size)

/-- Check the source equation in the original telescope. -/
def add (spec : Name) (d : Decl .impure) (target : Name)
    (arity : Nat) (ps : Array Nat) (flags : Array Bool) : TermElabM KernelCost := do
  let name := spec ++ `certified.total
  let ok ← checked (spec ++ `certified) d ps flags target arity
  let fn ← mkConstWithLevelParams spec
  let proof ← forallBoundedTelescope (← inferType fn) (some d.params.size) fun xs _ => do
    unless xs.size == d.params.size do throwError "parameter lists differ"
    let proof ← if (← getEnv).contains target then source ok fn xs target ps flags
      else
        let #[j] := ps | throwError "a forwarding closure must capture just the function"
        forwarded (spec ++ `certified) ok fn xs j arity
    mkLambdaFVars xs proof
  let proof ← instantiateMVars proof
  if proof.hasMVar then throwError "unresolved metavariables in {name}"
  let doc := if (← getEnv).contains target then
      s!"Each call to {spec} returns the closure for {target} applied to exactly its fixed arguments."
    else s!"Each call to {spec} returns its captured function. The lifted entry forwards every argument in order."
  addTheorem name (← inferType proof) proof doc

end ReturnClosure

/-- Try a returned partial application with a source definition or a checked forwarding entry. -/
def partialTotal (spec root : Name) (recording : Recording) (result : Certified) :
    DecisionM Certified := do
  let some d := recording.internalized.declarations.find? (·.name == root) | return result
  let some (.pap target args) := Direct.returned? d | return result
  let env ← getEnv
  let ns := spec ++ `certified
  unless env.contains (ns ++ `input) do return result
  unless env.contains target do
    let some entry := recording.internalized.declarations.find? (·.name == target) | return result
    let #[.fvar _] := args | return result
    unless ReturnClosure.forwards entry do return result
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
