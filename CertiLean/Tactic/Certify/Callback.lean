/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.Callback
public import CertiLean.Tactic.Certify.CallArguments
public import CertiLean.Tactic.Certify.Fresh
public import CertiLean.Tactic.Certify.Discharge
meta import Lean.Meta.ArgsPacker

/-!
# Source equations of callback wrappers

Use the exact closure slot and the ordered operands of a single application.
Lean packs the source telescope, including dependent arguments. The kernel
checks both the application equation and all of the emitted Clight body.
-/

public meta section

namespace CertiLean.Tactic.Certify

open Lean Meta Elab Compiler.LCNF CertiLean.EndToEnd CertiLean.EmitC
open Lean.Elab.Term (TermElabM exprToSyntax)

namespace Forward

/-- Record increments in execution order. Retaining the same operand twice
is allowed. The replay checks each effect against the current heap. -/
private def leading : Code .impure → List (FVarId × Bool) → List (FVarId × Bool) × Code .impure
  | .inc id 1 check false k, acc => leading k ((id, check) :: acc)
  | body, acc => (acc.reverse, body)

/-- Read the closure first, then the operands in application order. -/
def slots? (d : Decl .impure) : Option (Array Nat × Array Bool × List DirectCall.Borrow) := do
  let .code body := d.value | none
  let (used, rest) := leading body []
  let .fvar fn args ← Direct.returned? {d with value := .code rest} | none
  let flags := args.map fun | .erased => true | _ => false
  let live := args.filter fun | .erased => false | _ => true
  let ps ← Direct.parameterSlots? d (#[.fvar fn] ++ live)
  let borrows ← used.mapM fun (x, check) => do
    let i ← ps.findIdx? fun j => d.params[j]!.fvarId == x
    return (i, check)
  return (ps, flags, borrows)

/-- Verify the call to the precise application primitive, including its
external definition and signature. Only the C slots omit void arguments. -/
private def checked (ns : Name) (d : Decl .impure) (ps : Array Nat)
    (flags : Array Bool) (hs : List DirectCall.Borrow) : TermElabM Expr := do
  let input := mkCIdent (ns ++ `input)
  let fn := mkCIdent (ns ++ `function)
  let present := (Array.range d.params.size).filter fun i => !d.params[i]!.type.isVoid
  let a := Syntax.mkNumLit (toString present.size)
  let n := Syntax.mkNumLit (toString flags.size)
  let positions ← exprToSyntax (Calls.quote (ps.toList.map (fun i => present.idxOf i)))
  let erased ← exprToSyntax (Calls.quote flags.toList)
  let count := Syntax.mkNumLit (toString hs.length)
  let keeps ← exprToSyntax (toExpr hs)
  let c ← `((Callback.candidate $fn $count).get (by decide +kernel))
  let goal ← elabClosed (ns ++ `total) (← `(Callback.Checked $input ($c).1 ($c).2 $keeps
    ⟨$n, by decide, by decide⟩ $erased ⟨$a, $positions, rfl, by decide, by decide⟩))
  checkedRecord (mkAppN (mkConst ``Callback.Checked.mk) goal.getAppArgs) fun field =>
    field.isAppOf ``DirectCall.Layout.CheckPrepared || field.isAppOf ``DirectCall.Slots.Matches

/-- Wrapping a parameter in a subtype can insert a proof at the call
site. Reuse that proof only if projection recovers the very same parameter. -/
private def argument (x type : Expr) (actual : Option Expr) : MetaM Expr := do
  if let some term := actual then
    if ← isDefEq (← inferType term) type then
      for field in ← Retain.payloads term do
        if ← isDefEq (← inferType field) (← inferType x) <&&> isDefEq field x then return term
  Fresh.align x type

/-- Supply a type or proof erased by the compiler using the corresponding
source operand. A void world token can also be erased. A live term is
reconstructed from its own parameter, independently of the source call. -/
private def reconstruct (fn : Expr) (live : Array Expr) (flags : Array Bool)
    (token : Option Expr) (value : Expr) : TermElabM (Array Expr) := do
  let actual := (← whnf value).getAppArgs
  let mut ty ← inferType fn
  let mut j := 0
  let mut args := #[]
  for erase in flags, i in [:flags.size] do
    let .forallE _ domain rest _ ← whnf ty | throwError "callback arity mismatch"
    let x ← if erase then do
        let some term := actual[actual.size - flags.size + i]? | throwError "no erased argument"
        unless (← isProp domain) || (← isTypeFormerType domain) ||
            (← token.toList.anyM fun w => isDefEq term w) do
          throwError "source argument has runtime content"
        pure term
      else do
        let x ← argument live[j]! domain actual[actual.size - flags.size + i]?
        j := j + 1
        pure x
    args := args.push x
    ty := rest.instantiate1 x
  return args

/-- Match the complete return values through a common payload. Each
projection is proved injective before a payload equation can be used. -/
private def align (ok f arg result : Expr) : TermElabM Expr := do
  let value := mkApp f arg
  withLocalDeclD `z (← inferType value) fun z => do
    withLocalDeclD `y (← inferType result) fun y => do
      let candidates ← Retain.payloads y
      for field in ← Retain.payloads z do
        let t ← inferType field
        if t.containsFVar z.fvarId! then continue
        for out in candidates do
          unless ← isDefEq (← inferType out) t do continue
          let observe ← mkLambdaFVars #[z] field
          let view ← mkLambdaFVars #[y] out
          return ← Direct.agree (← mkAppM ``Callback.total
            #[ok, f, arg, observe, ← Retain.payloadInjection z field,
              view, ← Retain.payloadInjection y out, result])
      throwError "the callback and the source return different types"

/-- A result may store a predicate as type-level data alongside the
callback's value. Keep that predicate in the readback and abstract over
the sole runtime field. The constructor must be injective in this slot. -/
private def resultField (result : Expr) : TermElabM (Expr × Expr × Expr) := do
  let type ← whnf (← inferType result)
  let some n := type.getAppFn.constName? | throwError "not an inductive return"
  let info ← hasTrivialStructure? n
  let some field := info <|> (← hasTrivialImpureStructure? n) | throwError "not a wrapper"
  let ctor ← whnf result
  unless ctor.isAppOf field.ctorName do throwError "expected the wrapper constructor"
  let index := field.numParams + field.fieldIdx
  let some payload := ctor.getAppArgs[index]? | throwError "missing runtime field"
  let embed ← withLocalDeclD `v (← inferType payload) fun v => do
    mkLambdaFVars #[v] (mkAppN ctor.getAppFn (ctor.getAppArgs.set! index v))
  check embed
  let unique ← Term.withoutErrToSorry <| Term.elabTermAndSynthesize
    (← `(by intro a b h; cases h; rfl)) (← mkAppM ``Function.Injective #[embed])
  return (payload, embed, unique)

/-- Uncurry the supplied function over its own telescope, independent of
the wrapper's right hand side, and then check the source equation. -/
private def apply (ok fn : Expr) (live : Array Expr) (flags : Array Bool)
    (token : Option Expr) (result : Expr) : TermElabM Expr := do
  let (curried, names) ← forallBoundedTelescope (← inferType fn) (some flags.size)
      (whnfType := true) fun ys _ => do
    unless ys.size == flags.size do throwError "callback arity mismatch"
    let names ← ys.mapM fun x => return (← x.fvarId!.getDecl).userName
    return (← mkLambdaFVars ys (mkAppN fn ys), names)
  let packer : ArgsPacker := ⟨#[names]⟩
  let f ← packer.uncurry #[curried]
  let type ← inferType f
  let pack (value : Expr) := do
    let args ← reconstruct fn live flags token value
    let packed ← packer.pack type.bindingDomain! 0 args
    check packed
    return packed
  if let some p ← observing? (do align ok f (← pack result) result) then return p
  let (payload, embed, injective) ← resultField result
  let arg ← pack payload
  let t ← inferType result
  let id ← mkAppOptM ``id #[some t]
  let inj ← mkAppOptM ``Function.injective_id #[some t]
  Direct.agree (← mkAppM ``Callback.total #[ok, f, arg, embed, injective, id, inj, result])

/-- Expose the single field that survives compilation. Other dictionary
fields may specify a relation and disappear during erasure. -/
private partial def callback (x : Expr) : MetaM Expr := do
  let type ← whnf (← inferType x)
  if type.isForall then return x
  let some n := type.getAppFn.constName? | throwError "expected a callback"
  let info ← hasTrivialStructure? n
  let some field := info <|> (← hasTrivialImpureStructure? n) | throwError "no callback field"
  callback (mkProj n field.fieldIdx x)

/-- Introduce the source binders in order. A quotient argument changes
the types of later arguments, including callbacks with a proof parameter.
Bind those *inside* the quantifier over all representatives. -/
private def source (ok fn : Expr) (d : Decl .impure) (ps : Array Nat)
    (flags : Array Bool) (useReps : Bool) : TermElabM Expr := do
  go (List.range d.params.size) (← inferType fn) #[] #[]
where
  go (indices : List Nat) (ty : Expr) (xs raw : Array Expr) : TermElabM Expr := do
    match indices with
    | [] =>
      let f ← callback xs[ps[0]!]!
      let args := (ps.extract 1).map (raw[·]!)
      let token := if d.params.back?.any (·.type.isVoid) then xs.back? else none
      apply ok f args flags token (mkAppN fn xs)
    | i :: rest =>
      let ty ← if ty.isForall then pure ty else whnf ty
      let .forallE name dom body bi := ty | throwError "parameter lists differ"
      withLocalDecl name bi dom fun x => do
        if useReps && ps.contains i && ps[0]! != i then
          if let some rep ← representatives? dom then
            return ← withLocalDeclD `a rep.type fun a => do
              let q := mkApp rep.pack a
              let proof ← go rest (body.instantiate1 q) (xs.push q) (raw.push a)
              let prop ← mkLambdaFVars #[a] (← inferType proof)
              let result ← mkAppM ``Callback.forAllReps
                #[rep.pack, rep.onto, x, prop, ← mkLambdaFVars #[a] proof]
              mkLambdaFVars #[x] result
        let proof ← go rest (body.instantiate1 x) (xs.push x) (raw.push x)
        mkLambdaFVars #[x] proof

/-- Check a direct callback or a callback in the single data field of a
dictionary. The theorem quantifies over the original source binders. -/
def add (spec : Name) (d : Decl .impure) (ps : Array Nat) (flags : Array Bool)
    (hs : List DirectCall.Borrow) : TermElabM KernelCost := do
  let name := spec ++ `certified.total
  let ok ← checked (spec ++ `certified) d ps flags hs
  let info ← getConstInfo spec
  let fn := mkConst spec (info.levelParams.map Level.param)
  let proof ← match ← observing? (source ok fn d ps flags false) with
    | some p => pure p
    | none => source ok fn d ps flags true
  let proof ← instantiateMVars proof
  if proof.hasMVar then throwError "unresolved metavariables in {name}"
  addTheorem name (← inferType proof) proof
    s!"Every call to {spec} returns its Lean value when the runtime implements its callback."

end Forward

/-- A source result for an indirect call, conditional on its callback contract. -/
def callbackTotal (spec root : Name) (recording : Recording) (result : Certified) :
    DecisionM Certified := do
  let some d := recording.internalized.declarations.find? (·.name == root) | return result
  let some (ps, flags, hs) := Forward.slots? d | return result
  let ns := spec ++ `certified
  unless (← getEnv).contains (ns ++ `input) && (← getEnv).contains (ns ++ `function) do
    return result
  let inputs := (List.range d.params.size).map fun j =>
    if j == ps[0]! then TotalRepresentation.closure
    else if ps.contains j then .callbackValue else .ignored
  withObjectTotal spec result "callbackTotal"
    { runtime := .callback, inputs, output := .callbackValue }
    (Forward.add spec d ps flags hs)

end CertiLean.Tactic.Certify
