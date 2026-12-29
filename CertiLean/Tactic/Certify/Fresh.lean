/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.Route.Constructor
public import CertiLean.Tactic.Certify.ObjectIndexRoute

/-! # Generate source proofs for fresh constructors with object fields -/

public meta section

namespace CertiLean.Tactic.Certify.Fresh

open Lean Meta Elab Compiler.LCNF CertiLean.EndToEnd Closing.Input CertiLean.Source.Claim
open Lean.Elab.Term (TermElabM)

/-- Preserve the correspondence between Lean parameters, their object images
and the runtime slots, including the erased arguments. -/
private def withRoots (params : Array (Param .impure)) (xs : Array Expr)
    (k : Array (Option Expr) → Expr → TermElabM Expr) : TermElabM Expr := do
  let rec go (i : Nat) (vs : Array (Option Expr)) (roots : Array Expr) : TermElabM Expr := do
    if h : i < params.size then
      if params[i].type.isConstOf ``lcErased || params[i].type.isVoid then
        go (i+1) (vs.push none) (roots.push (mkConst ``erasedRoot))
      else do
        let ty ← mkAppM ``ObjectArgument #[xs[i]!]
        withLocalDeclD (Name.mkSimple s!"rep{i}") ty fun v => do
          let root ← mkAppM ``ObjectArgument.root #[v]
          mkLambdaFVars #[v] (← go (i+1) (vs.push (some v)) (roots.push root))
    else k vs (← mkListLit (mkConst ``RootImage) roots.toList)
  go 0 #[] #[]

/-- Peel only wrappers that the compiler actually removes. -/
private def wrapper? (t : Expr) : MetaM (Option (Expr × Expr)) := do
  let t ← whnf t
  let .const n us := t.getAppFn | return none
  let info ← hasTrivialStructure? n
  let some trivial := info <|> (← hasTrivialImpureStructure? n) | return none
  let ctor := mkAppN (mkConst trivial.ctorName us) t.getAppArgs
  let .forallE _ domain body _ ← inferType ctor | return none
  if body.isForall || body.hasLooseBVars then return none
  return some (ctor, domain)

/-- Align erased wrappers on the argument side and the stored field side.
The final equality checks the projections at the actual source argument. -/
partial def align (x type : Expr) : MetaM Expr := do
  let t ← inferType x
  if ← isDefEq t type then return x
  if let some (ctor, domain) ← wrapper? type then
    return mkApp ctor (← align x domain)
  let t ← whnf t
  if let some n := t.getAppFn.constName? then
    let outer ← hasTrivialStructure? n
    if let some info := outer <|> (← hasTrivialImpureStructure? n) then
      return ← align (mkProj n info.fieldIdx x) type
  throwError "cannot store {t} as {type}"

/-- A missing erased proof records its type in the reconstructed constructor
and the proof supplied by the actual Lean result. -/
private abbrev Rebuilt := Except (Expr × Expr) (Expr × List Expr)

/-- Rebuild the original constructor from its stored operands. Erased type
parameters retain their source instantiation. A proof field may depend on the
objects already read, so its domain is computed from the partial application.
A wrapper removed by the compiler has no allocation of its own. -/
private partial def unpack (ctor : Name) (value tuple : Expr) (arity : Nat)
    (proofs : List Expr) (token : Option Expr) : MetaM Rebuilt := do
  let body ← whnf value
  let some head := body.getAppFn.constName? | throwError "expected a constructor"
  let c ← getConstInfoCtor head
  let source := body.getAppArgs
  let mut app := mkAppN body.getAppFn (source.extract 0 c.numParams)
  let mut rest := tuple
  let mut proofs := proofs
  let mut count := 0
  let outer ← hasTrivialStructure? c.induct
  let wrapper := outer <|> (← hasTrivialImpureStructure? c.induct)
  for j in [:c.numFields] do
    let .forallE _ domain _ _ ← inferType app | throwError "expected constructor field"
    let some original := source[c.numParams + j]? | throwError "missing constructor argument"
    if ← isProp domain then
      let h :: tail := proofs | return .error (domain, original)
      proofs := tail
      app := mkApp app h
    else if ← isTypeFormerType domain then
      app := mkApp app original
    else if domain.isAppOf ``ST.Internal.Void then
      -- The ABI drops the state slot. Reuse only the input token. The
      -- final source equation checks that the action preserves it.
      let some state := token | throwError "no incoming state token"
      unless ← isDefEq (← inferType state) domain do throwError "wrong state token type"
      app := mkApp app state
    else if head == ctor then
      app := mkApp app (← align (← mkAppM ``Prod.fst #[rest]) domain)
      rest ← mkAppM ``Prod.snd #[rest]
      count := count + 1
    else
      let some info := wrapper | throwError "expected {ctor} in {body}"
      unless info.fieldIdx == j do throwError "not an erased wrapper"
      match ← unpack ctor original tuple arity proofs token with
      | .error e => return .error e
      | .ok (nested, tail) =>
        proofs := tail
        app := mkApp app nested
        count := arity
  unless count == arity do throwError "field count"
  return .ok (app, proofs)

/-- Each erased proof restricts the field tuple to the subtype where its
domain holds. The original constructor supplies the proof at this tuple.
The resulting packer is a total function on the restricted domain. -/
private partial def packFields (ctor : Name) (value : Expr) (arity : Nat)
    (fields : Expr) (token : Option Expr) (depth : Nat := 0) : MetaM (Expr × Expr) := do
  let domain := (← inferType fields).appArg!
  withLocalDeclD `fields domain fun tuple => do
    let mut data := tuple
    let mut proofs := []
    for _ in [:depth] do
      proofs := (← mkAppM ``Subtype.property #[data]) :: proofs
      data ← mkAppM ``Subtype.val #[data]
    match ← unpack ctor value data arity proofs token with
    | .ok (result, []) => return (fields, ← mkLambdaFVars #[tuple] result)
    | .ok _ => throwError "unused erased proof"
    | .error (type, h) =>
      let predicate ← mkLambdaFVars #[tuple] type
      let next ← mkAppM ``ConstructorFields.require #[fields, predicate, h]
      packFields ctor value arity next token (depth + 1)

/-- Assemble a proof at the source declaration’s own universe levels. -/
private def generate (spec : Name) (d : Decl .impure) (c : CtorInfo) (slots : Array Nat) :
    TermElabM Expr := do
  let ns := spec ++ `certified
  let input := mkCIdent (ns ++ `input)
  let graph ← elabClosed (ns ++ `total)
    (← `((show TreeCheck $input from
      ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩)))
  let info ← getConstInfo spec
  let f := mkConst spec (info.levelParams.map Level.param)
  forallBoundedTelescope (← inferType f) (some d.params.size) fun xs _ => do
    unless xs.size == d.params.size do throwError "the source and entry arities differ"
    let value := mkAppN f xs
    let p ← withRoots d.params xs fun vs roots => do
      let mut payload := mkConst ``ConstructorFields.nil
      for i in slots.reverse do
        let some v := vs[i]! | throwError "erased argument"
        payload ← mkAppM ``ConstructorFields.cons #[v, payload]
      let token := if d.params.back?.any (·.type.isVoid) then xs.back? else none
      let (fields, pack) ← packFields c.name value slots.size payload token
      let arity ← mkEqRefl (mkRawNatLit xs.size)
      let images := mkApp (mkConst ``rootImages) roots
      let expected ← mkAppM ``Image.ctor #[mkRawNatLit c.cidx, ← mkAppM ``ConstructorFields.images #[fields]]
      let eq ← mkEqRefl (← mkAppM ``Option.some #[expected])
      mkAppM ``TreeCheck.construct #[graph, mkConst (ns ++ `refines), images, arity,
        mkApp (mkConst ``rootImages_fit) roots, fields, mkRawNatLit c.cidx, pack, value,
        ← mkEqRefl value, eq]
    mkLambdaFVars xs (← instantiateMVars p)

/-- Try only complete, direct constructor bodies. The proof checks the actual
entry, including its call graph, field order, tag and final return. -/
def total (spec root : Name) (recording : Recording) (result : Certified) :
    DecisionM Certified := do
  let some d := recording.internalized.declarations.find? (·.name == root) | return result
  let .code (.let l (.return x)) := d.value | return result
  let .ctor c args _ := l.value | return result
  if x != l.fvarId || args.isEmpty || c.usize != 0 || c.ssize != 0 then return result
  let mut slots := #[]
  for arg in args do
    let .fvar x := arg | return result
    let some i := d.params.findIdx? (·.fvarId == x) | return result
    slots := slots.push i
  let inputs := d.params.toList.filterMap fun p =>
    if p.type.isConstOf ``lcErased || p.type.isVoid then none else some TotalRepresentation.retainedTree
  withObjectTotal spec result "constructorTotal"
    { runtime := .dispatcher, inputs, output := .retainedTree } do
      let proof ← generate spec d c slots
      addTheorem (spec ++ `certified.total) (← inferType proof) proof
        s!"Every call on the represented argument trees terminates. Reading the fresh \
          constructor in final memory gives exactly the Lean result of {spec}."

end CertiLean.Tactic.Certify.Fresh
