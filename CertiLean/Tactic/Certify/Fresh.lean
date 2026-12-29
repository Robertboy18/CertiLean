/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.Construction
public import CertiLean.Tactic.Certify.Written
public import CertiLean.Tactic.Certify.ObjectIndexRoute

/-! # Generate source proofs for fresh constructors with object fields -/

public meta section

namespace CertiLean.Tactic.Certify.Fresh

open Lean Meta Elab Compiler.LCNF CertiLean.EndToEnd Closing.Input CertiLean.Source.Claim
open Lean.Elab.Term (TermElabM)

/-- Quantify over an arbitrary argument representation. An unchecked
retain additionally requires a heap object. The equality refines the image
without changing how the original value is represented. -/
def withArgument (name : Name) (value : Expr) (heap : Bool)
    (finish : Expr → TermElabM Expr) : TermElabM Expr := do
  withLocalDeclD name (← mkAppM ``ObjectArgument #[value]) fun v => do
    unless heap do return ← mkLambdaFVars #[v] (← finish v)
    withLocalDeclD `tag (mkConst ``Nat) fun tag =>
      withLocalDeclD `fields (mkApp (mkConst ``List [.zero]) (mkConst ``Image)) fun fields => do
        let image := mkApp2 (mkConst ``Image.ctor) tag fields
        let eq ← mkEq (← mkAppM ``ObjectArgument.image #[v]) image
        withLocalDeclD `allocated eq fun h => do
          let obj ← mkAppM ``ObjectArgument.atImage #[v, image, h]
          mkLambdaFVars #[v, tag, fields, h] (← finish obj)

/-- Preserve the correspondence between Lean parameters, their object images
and the runtime slots, including the erased arguments. -/
private def withRoots (heap : List FVarId) (params : Array (Param .impure)) (xs : Array Expr)
    (k : Array (Option Expr) → Expr → TermElabM Expr) : TermElabM Expr := do
  let rec go (i : Nat) (vs : Array (Option Expr)) (roots : Array Expr) : TermElabM Expr := do
    if h : i < params.size then
      if params[i].type.isConstOf ``lcErased || params[i].type.isVoid then
        go (i+1) (vs.push none) (roots.push (mkConst ``erasedRoot))
      else do
        let name := Name.mkSimple s!"rep{i}"
        withArgument name xs[i]! (heap.contains params[i].fvarId) fun v => do
          let root ← mkAppM ``ObjectArgument.root #[v]
          go (i+1) (vs.push (some v)) (roots.push root)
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

/-- A constructor operand is either one of the represented arguments or a
local immediate. Nullary constructors keep their declaration name so the
source packer can check which constructor the tag denotes. -/
private inductive Slot where
  | argument (index : Nat)
  | literal (n : Nat)
  | nullary (name : Name) (tag : Nat)

/-- Follow the assignments that can precede an all-object constructor.
The kernel checks the actual local bindings separately. -/
private structure Prefix where
  heap : List FVarId := []
  locals : List (FVarId × Slot) := []
  literals : Bool := false

private def prefixOf (acc : Prefix) : Code .impure → Option (Prefix × CtorInfo × Array (Arg .impure))
  | .inc x _ checked persistent next =>
    prefixOf (if checked || persistent then acc else {acc with heap := x :: acc.heap}) next
  | .let l next => do
    match l.value with
    | .lit (.nat n) =>
      prefixOf {acc with locals := (l.fvarId, .literal n) :: acc.locals, literals := true} next
    | .ctor c args _ =>
      if c.isScalar && args.isEmpty then
        prefixOf {acc with locals := (l.fvarId, .nullary c.name c.cidx) :: acc.locals} next
      else
        let .return x := next | none
        guard (x == l.fvarId && !args.isEmpty && c.usize == 0 && c.ssize == 0)
        return (acc, c, args)
    | _ => none
  | _ => none

/-- Read a constant slot with its own canonical encoding. -/
private def Slot.argumentOf (vs : Array (Option Expr)) : Slot → MetaM Expr
  | .argument i => do
    let some v := vs[i]! | throwError "erased argument"
    return v
  | .literal n | .nullary _ n => do
    let value := mkRawNatLit n
    let goal ← mkAppM ``LT.lt #[value, mkApp (mkConst ``Runtime.smallNatBound)
      (mkConst ``RuntimeLimits.lean64)]
    mkAppM ``ObjectArgument.immediate #[value, ← mkDecideProof goal]

/-- A missing erased proof records its type in the reconstructed constructor
and the proof supplied by the actual Lean result. -/
private abbrev Rebuilt := Except (Expr × Expr) (Expr × List Expr)

/-- A proof-carrying wrapper can depend on an earlier decoded field. Rebuild
its data slot at the new parameter, and let the ordinary field packer demand
the erased proof at that slot. The original value supplies the proof only at
the actual tuple. -/
private partial def alignField (x type original : Expr) (proofs : List Expr) : MetaM Rebuilt := do
  if let some value ← observing? (align x type) then return .ok (value, proofs)
  -- A dependent argument may now be indexed by the decoded tuple.
  -- The stored type and the new type coincide at the actual tuple.
  let ty ← inferType x
  if ← isDefEq ty (← inferType original) then
    let h :: tail := proofs | return .error (← mkEq ty type, ← mkEqRefl ty)
    return .ok (← mkAppM ``cast #[h, x], tail)
  let t ← whnf type
  let .const n us := t.getAppFn | throwError "expected a field type"
  let erased ← hasTrivialStructure? n
  let some info := erased <|> (← hasTrivialImpureStructure? n)
    | throwError "cannot store {← inferType x} as {type}"
  let c ← getConstInfoCtor info.ctorName
  unless c.numParams == t.getAppNumArgs do throwError "indexed field"
  let mut app := mkAppN (mkConst c.name us) t.getAppArgs
  let mut proofs := proofs
  for j in [:c.numFields] do
    let .forallE _ domain _ _ ← inferType app | throwError "expected wrapper field"
    let actual := mkProj n j original
    if j == info.fieldIdx then
      match ← alignField x domain actual proofs with
      | .ok (value, tail) =>
        app := mkApp app value
        proofs := tail
      | .error e => return .error e
    else if ← isProp domain then
      let h :: tail := proofs | return .error (domain, actual)
      proofs := tail
      app := mkApp app h
    else throwError "expected an erased proof"
  return .ok (app, proofs)

/-- Rebuild the original constructor from its stored operands. Erased type
parameters retain their source instantiation. A proof field may depend on the
objects already read, so its domain is computed from the partial application.
A wrapper removed by the compiler has no allocation of its own. -/
private partial def unpack (ctor : Name) (value tuple : Expr) (slots : Array Slot)
    (proofs : List Expr) (token : Option Expr) : MetaM Rebuilt := do
  let body ← whnf value
  let some head := body.getAppFn.constName? | throwError "expected a constructor"
  let c ← getConstInfoCtor head
  let source := body.getAppArgs
  let mut app := mkAppN body.getAppFn (source.extract 0 c.numParams)
  let mut rest := tuple
  let mut proofs := proofs
  let mut count : Nat := 0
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
      match slots[count]? with
      | some (Slot.nullary name tag) =>
        let c ← getConstInfoCtor name
        let field ← whnf original
        unless c.numFields == 0 && c.cidx == tag && field.isAppOf name do
          throwError "expected the nullary constructor {name}"
        app := mkApp app field
      | some _ =>
        match ← alignField (← mkAppM ``Prod.fst #[rest]) domain original proofs with
        | .ok (value, tail) =>
          app := mkApp app value
          proofs := tail
        | .error e => return .error e
      | none => throwError "missing stored field"
      rest ← mkAppM ``Prod.snd #[rest]
      count := count + 1
    else
      let some info := wrapper | throwError "expected {ctor} in {body}"
      unless info.fieldIdx == j do throwError "not an erased wrapper"
      match ← unpack ctor original tuple slots proofs token with
      | .error e => return .error e
      | .ok (nested, tail) =>
        proofs := tail
        app := mkApp app nested
        count := slots.size
  unless count == slots.size do throwError "field count"
  return .ok (app, proofs)

/-- Reconstruct the result from a projected field. This uses the same
source constructor and erased state checks as an all-argument packer. -/
def packLeaf (ctor : Name) (value leaf : Expr) (token : Option Expr) : MetaM Expr := do
  withLocalDeclD `leaf (← inferType leaf) fun x => do
    let fields ← mkAppM ``Prod.mk #[x, mkConst ``Unit.unit]
    let .ok (wrapped, []) ← unpack ctor value fields #[.argument 0] [] token
      | throwError "the projected field needs additional proof arguments"
    mkLambdaFVars #[x] wrapped

/-- Each erased proof restricts the field tuple to the subtype where its
domain holds. The original constructor supplies the proof at this tuple.
The resulting packer is a total function on the restricted domain. -/
private partial def packFields (ctor : Name) (value : Expr) (slots : Array Slot)
    (fields : Expr) (token : Option Expr) (depth : Nat := 0) : MetaM (Expr × Expr) := do
  let domain := (← inferType fields).appArg!
  withLocalDeclD `fields domain fun tuple => do
    let mut data := tuple
    let mut proofs := []
    for _ in [:depth] do
      proofs := (← mkAppM ``Subtype.property #[data]) :: proofs
      data ← mkAppM ``Subtype.val #[data]
    match ← unpack ctor value data slots proofs token with
    | .ok (result, []) => return (fields, ← mkLambdaFVars #[tuple] result)
    | .ok _ => throwError "unused erased proof"
    | .error (type, h) =>
      let predicate ← mkLambdaFVars #[tuple] type
      let next ← mkAppM ``ConstructorFields.require #[fields, predicate, h]
      packFields ctor value slots next token (depth + 1)

/-- Assemble a proof at the source declaration’s own universe levels. -/
private def generate (spec : Name) (d : Decl .impure) (c : CtorInfo) (slots : Array Slot)
    (head : Prefix) :
    TermElabM Expr := do
  let ns := spec ++ `certified
  let input := mkCIdent (ns ++ `input)
  let graph ← if head.literals then
      elabClosed (ns ++ `total)
        (← `(TreeCheck.literalGraph $input (by decide +kernel) (by decide +kernel)
          (by decide +kernel) (by decide +kernel)))
    else
      elabClosed (ns ++ `total)
        (← `((show TreeCheck $input from
          ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩)))
  let info ← getConstInfo spec
  let f := mkConst spec (info.levelParams.map Level.param)
  forallBoundedTelescope (← inferType f) (some d.params.size) fun xs _ => do
    unless xs.size == d.params.size do throwError "the source and entry arities differ"
    let value := mkAppN f xs
    let p ← withRoots head.heap d.params xs fun vs roots => do
      let mut payload := mkConst ``ConstructorFields.nil
      for slot in slots.reverse do
        let v ← slot.argumentOf vs
        payload ← mkAppM ``ConstructorFields.cons #[v, payload]
      let token := if d.params.back?.any (·.type.isVoid) then xs.back? else none
      -- Prefer definitional equality. For dependent fields a simplification
      -- can expose the constructor whose erased proof the tuple must carry.
      -- The returned equality still targets the original source application.
      let (fields, pack, agree) ←
        if let some (fields, pack) ← observing? (packFields c.name value slots payload token) then
          pure (fields, pack, ← mkEqRefl value)
        else do
          let ctx ← Simp.mkContext { decide := false } #[← getSimpTheorems]
          let (r, _) ← simp (← whnf value) ctx
          let some proof := r.proof? | throwError "no source rewrite"
          let (fields, pack) ← packFields c.name r.expr slots payload token
          pure (fields, pack, ← mkEqSymm proof)
      let arity ← mkEqRefl (mkRawNatLit xs.size)
      let images := mkApp (mkConst ``rootImages) roots
      let data ← mkAppM ``ConstructorFields.images #[fields]
      let expected ← mkAppM ``Image.ctor #[mkRawNatLit c.cidx, data]
      let eq ← mkEqRefl (← mkAppM ``Option.some #[expected])
      let args := #[images, arity, mkApp (mkConst ``rootImages_fit) roots,
        fields, mkRawNatLit c.cidx, pack, value, agree, eq]
      let reached := ns ++ `refines_reached
      let direct := mkConst (ns ++ `refines)
      let hasRuns := (← getEnv).contains reached
      if !head.literals then
        if let some original ← observing? (mkAppM ``TreeCheck.construct (#[graph, direct] ++ args)) then
          return original
      let graph ← if head.literals then pure graph
        else mkAppM ``TreeCheck.sound #[graph, mkConst ``dispatcherIds]
      let runs ← if hasRuns then pure (mkConst reached)
        else mkAppM ``ModuleCallRefinesAt.reachedRuns #[direct]
      let literal ← if head.literals then
          mkEqRefl (mkApp (mkConst ``Runtime.LiteralEvaluation) (mkConst ``RuntimeLimits.lean64))
        else pure (mkConst ``True.intro)
      mkAppM ``TreeCheck.constructOfRuns (#[graph, runs, toExpr head.literals, literal] ++ args)
    mkLambdaFVars xs (← instantiateMVars p)

/-- Check the field packer for every allocation represented in a result. -/
def represent (tree : Construction.Tree) (fields : List (Construction.Path × Expr))
    (value : Expr) (token : Option Expr) : MetaM Expr := do
  let pack := fun ctor term n operands =>
    packFields ctor term ((Array.range n).map Slot.argument) operands token
  tree.represent fields pack value

/-- Build a sequence of nested constructors using the same packers and
entry representations as a single allocation. -/
private def sequenceTotal (spec : Name) (d : Decl .impure) (recording : Recording)
    (result : Certified) : DecisionM Certified := do
  let some plan := Construction.plan? recording d | return result
  if plan.projected && !(← getEnv).contains (spec ++ `certified.inline_closure) then return result
  let mixed := d.params.any fun p => !EmitC.Direct.isObjectType p.type
  let inputs := d.params.toList.filterMap fun p =>
    if p.type.isConstOf ``lcErased || p.type.isVoid then none
    else if EmitC.Direct.isObjectType p.type then some TotalRepresentation.retainedTree
    else some TotalRepresentation.scalar
  withObjectTotal spec result "constructionTotal"
    { runtime := if plan.projected then .headerDispatcher else .dispatcher,
      inputs, output := .retainedTree } do
      let ns := spec ++ `certified
      let info ← getConstInfo spec
      let f := mkConst spec (info.levelParams.map Level.param)
      let proof ← forallBoundedTelescope (← inferType f) (some d.params.size) fun xs _ => do
        unless xs.size == d.params.size do throwError "the source and entry arities differ"
        let value := mkAppN f xs
        let token := if d.params.back?.any (·.type.isVoid) then xs.back? else none
        let views := mixed || (← Construction.needsViews xs (plan.result.paths ++ plan.heap))
        let sig? ← if views then some <$> Construction.signature ns d.params xs else pure none
        let p ← Construction.withInputs withArgument d.params xs plan.result.paths plan.heap
            (views := views) fun vs roots => do
          let field ← represent plan.result vs value token
          plan.prove ns roots field value sig?
        mkLambdaFVars xs (← instantiateMVars p)
      addTheorem (ns ++ `total) (← inferType proof) proof
        s!"Every represented call terminates. Reading each constructor from final \
          memory yields the Lean result of {spec}. The source layout initializes unread \
          scalar slots to zero. These projections only read object fields."

/-- Start with single allocations. The proof checks the actual
entry, including its call graph, field order, tag and final return. -/
def total (spec root : Name) (recording : Recording) (result : Certified) :
    DecisionM Certified := do
  let some d := recording.internalized.declarations.find? (·.name == root) | return result
  let .code code := d.value | return result
  if let some plan := WrittenRoute.plan? d then
    return ← WrittenRoute.total withArgument represent align spec d plan result
  let some (head, c, args) := prefixOf {} code | return ← sequenceTotal spec d recording result
  let mut slots := #[]
  for arg in args do
    let .fvar x := arg | return result
    if let some slot := head.locals.lookup x then
      slots := slots.push slot
    else
      let some i := d.params.findIdx? (·.fvarId == x) | return result
      slots := slots.push (.argument i)
  let inputs := d.params.toList.filterMap fun p =>
    if p.type.isConstOf ``lcErased || p.type.isVoid then none else some TotalRepresentation.retainedTree
  withObjectTotal spec result "constructorTotal"
    { runtime := .dispatcher, inputs, output := .retainedTree } do
      let proof ← generate spec d c slots head
      addTheorem (spec ++ `certified.total) (← inferType proof) proof
        s!"Every call on the represented argument trees terminates. Reading the fresh \
          constructor in final memory gives exactly the Lean result of {spec}."

end CertiLean.Tactic.Certify.Fresh
