/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.Fresh

/-! # Read nested object projections from the original Lean argument -/

public meta section

namespace CertiLean.Tactic.Certify.Project
open Lean Meta Elab Compiler.LCNF CertiLean.EndToEnd Closing.Input CertiLean.Source.Claim
open Lean.Elab.Term (TermElabM)

/-- The full constructor layout and the selected object slot. -/
private structure Step where
  info : CtorInfo
  slot : Nat

/-- The only recognized nodes are projections and a final retain of the selected field. -/
private def path? : Code .impure → Option (FVarId × List Nat × Bool)
  | .inc x _ checksRc persistent (.return y) =>
    if x == y then some (x, [], !(checksRc || persistent)) else none
  | .let l tail => do
    let .oproj i a := l.value | none
    let (x, rest, heap) ← path? tail
    guard (x == l.fvarId)
    return (a, i :: rest, heap)
  | _ => none

/-- Select the Lean field by the slot it occupies, accounting for erased
proof fields and the compiler's separation of object and scalar fields. -/
private def objectSlot (ctor : Name) (slot : Nat) : MetaM (CtorInfo × Nat) := do
  let layout ← getCtorLayout ctor
  for field in layout.fieldInfo, j in [:layout.fieldInfo.size] do
    if let .object k _ := field then
      if slot == k && slot < layout.ctorInfo.size then return (layout.ctorInfo, j)
  throwError "{ctor} has no object slot {slot}"

/-- Follow the source fields that actually occupy the requested object slots. -/
private partial def tracePath (x : Expr) (slots : List Nat) (trail : List Step) :
    MetaM (Expr × List Step) := do
  let i :: rest := slots | return (x, trail)
  let t ← whnf (← inferType x)
  let .const n _ := t.getAppFn | throwError "not an inductive"
  let some (.inductInfo ty) := (← getEnv).find? n | throwError "unknown inductive"
  let [ctor] := ty.ctors | throwError "the tag is not known"
  let outer ← hasTrivialStructure? n
  if let some info := outer <|> (← hasTrivialImpureStructure? n) then
    return ← tracePath (mkProj n info.fieldIdx x) slots trail
  let (c, j) ← objectSlot ctor i
  tracePath (mkProj n j x) rest (⟨c, i⟩ :: trail)

/-- A dependent proof argument can rule out a constructor. Keep the
contradiction as an explicit conjunct, checked at all of its fields. -/
private def excluded? (tail : Expr) (count : Nat) : MetaM (Option Expr) :=
  forallBoundedTelescope tail (some count) fun rest _ => do
    for h in rest do
      let t ← inferType h
      unless ← isProp t do continue
      if let some dec ← observing? (mkDecide t) then
        unless ← isDefEq dec (mkConst ``Bool.false) do continue
        let contra ← mkDecideProof (mkNot t)
        let p := mkApp contra h
        if ← isDefEq (← inferType p) (mkConst ``False) then
          return some (← mkLambdaFVars rest p)
    return none

/-- Check a shared field on every constructor of a sum. The theorem has
one conjunct per constructor with all its fields quantified. A missing slot,
a different source equation on a possible branch or an indexed family stops this
rule. Single-constructor records keep the direct projection theorem. -/
private def allShapes (f : Expr) (arity pos : Nat) (slots : List Nat)
    (finish : Array Expr → Expr → List Step → TermElabM Expr) : TermElabM Expr := do
  forallBoundedTelescope (← inferType f) (some pos) fun before type => do
    let .forallE binder dom body bi := type | throwError "no projected parameter"
    let supply (arg leaf : Expr) (trail : List Step) :=
      forallBoundedTelescope (body.instantiate1 arg) (some (arity - pos - 1)) fun rest _ => do
        let xs := before.push arg ++ rest
        unless xs.size == arity do throwError "the source and entry arities differ"
        mkLambdaFVars rest (← finish xs leaf trail)
    -- Erased predicates can restrict a sum to precisely the constructors
    -- carrying the selected field. Quantify over the proof in each branch.
    let t ← whnf dom
    let peel : TermElabM (Expr × Option Expr) := do
      if let (``Subtype, #[carrier, pred]) := t.getAppFnArgs then
        let carrier ← whnf carrier
        if let some name := carrier.getAppFn.constName? then
          let some (.inductInfo ty) := (← getEnv).find? name | return (t, none)
          if ty.numIndices == 0 && ty.ctors.length > 1 then
            return (carrier, some pred)
      return (t, none)
    let (t, predicate?) ← peel
    let .const n levels := t.getAppFn | throwError "expected an inductive parameter"
    let ty ← getConstInfoInduct n
    if ty.ctors.length == 1 then
      return ← withLocalDecl binder bi dom fun x => do
        let (leaf, trail) ← tracePath x slots []
        mkLambdaFVars (before.push x) (← supply x leaf trail)
    unless ty.numIndices == 0 && !ty.isUnsafe do throwError "expected an unindexed sum"
    let i :: steps := slots | throwError "expected a field selection"
    let mut cases? := none
    let mut live := false
    for ctor in ty.ctors.reverse do
      let head := mkAppN (mkConst ctor levels) t.getAppArgs
      let (ok, branch) ← forallTelescope (← inferType head) fun fields _ => do
        let raw := mkAppN head fields
        let check (arg : Expr) (binders : Array Expr) : TermElabM (Bool × Expr) := do
          if let some proof ← excluded? (body.instantiate1 arg) (arity - pos - 1) then
            return (false, ← mkLambdaFVars binders proof)
          let (c, j) ← objectSlot ctor i
          let some field := fields[j]? | throwError "missing field"
          let (leaf, trail) ← tracePath field steps [⟨c, i⟩]
          return (true, ← mkLambdaFVars binders (← supply arg leaf trail))
        let some pred := predicate? | return ← check raw fields
        withLocalDeclD `valid (mkApp pred raw) fun h => do
          let binders := fields.push h
          -- An empty index of the predicate excludes this constructor.
          if let some contra ← observing? do
            let goal ← mkFreshExprSyntheticOpaqueMVar (mkConst ``False)
            unless (← goal.mvarId!.cases h.fvarId!).isEmpty do failure
            instantiateMVars goal
          then return (false, ← mkLambdaFVars binders contra)
          check (← mkAppOptM ``Subtype.mk #[none, some pred, some raw, some h]) binders
      live := live || ok
      cases? ← match cases? with
        | none => pure (some branch)
        | some later => some <$> mkAppM ``And.intro #[branch, later]
    unless live do throwError "no reachable constructor"
    let some proof := cases? | throwError "no constructor"
    mkLambdaFVars before proof

/-- Put a represented value at its actual slot and quantify over every other live input. -/
private def withSlots (count pos : Nat) (erased : Nat → Bool)
    (k : Expr → Expr → TermElabM Expr) : TermElabM Expr := do
  let rec fill (i : Nat) (xs : Array Expr) : TermElabM Expr := do
    if i >= count then
      k (← mkListLit (mkConst ``RootImage) (xs.toList.take pos))
        (← mkListLit (mkConst ``RootImage) (xs.toList.drop pos))
    else if i == pos then fill (i+1) xs
    else if erased i then fill (i+1) (xs.push (mkConst ``erasedRoot))
    else
      withLocalDeclD (Name.mkSimple s!"other{i}") (mkConst ``RootImage) fun a => do
        mkLambdaFVars #[a] (← fill (i+1) (xs.push a))
  termination_by count - i
  fill 0 #[]

open CertiLean.Runtime in
/-- Each sibling is arbitrary. The size and tag bounds are discharged by reduction. -/
private def surround (step : Step) (x : Expr) (k : Expr → TermElabM Expr) : TermElabM Expr :=
  withSlots step.info.size step.slot (fun _ => false) fun pre post => do
    let c := step.info
    let info := mkApp5 (mkConst ``CtorInfo.mk) (toExpr c.name)
      (mkRawNatLit c.cidx) (mkRawNatLit c.size) (mkRawNatLit c.usize) (mkRawNatLit c.ssize)
    let ready ← mkAppM ``CtorReady #[mkConst ``RuntimeLimits.lean64, info]
    let ok ← mkDecideProof (← unfoldDefinition ready)
    let i := (← inferType x).appArg!
    k (mkAppN (mkConst ``Focus.parent) #[i, x, pre, post, info, ok, ← mkEqRefl (mkRawNatLit c.size)])

/-- Read the path from the source, then let the kernel check both the Lean
equation and the evaluation of the actual projection chain on the input images. -/
private def generate (spec : Name) (d : Decl .impure) (pos : Nat) (slots : List Nat)
    (forward heap : Bool) :
    TermElabM Expr := do
  let ns := spec ++ `certified
  let input := mkCIdent (ns ++ `input)
  let graph ← elabClosed (ns ++ `total)
    (← `((show TreeCheck $input from
      ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩)))
  let info ← getConstInfo spec
  let f := mkConst spec (info.levelParams.map Level.param)
  allShapes f d.params.size pos slots fun xs leaf trail => do
    let value := mkAppN f xs
    let leaf ← Fresh.align leaf (← inferType value)
    unless ← isDefEq leaf value do throwError "the projection does not match {value}"
    let rec wrap (field x : Expr) : List Step → TermElabM Expr
      | step :: tail => surround step x fun r => wrap field r tail
      | [] => withSlots xs.size pos (fun i => d.params[i]!.type.isConstOf ``lcErased) fun pre post => do
        let arity ← mkEqRefl (mkRawNatLit xs.size)
        let forest ← mkAppM ``Focus.forest #[x, pre, post]
        let expected ← mkAppM ``ObjectArgument.image #[field]
        let eq ← mkEqRefl (← mkAppM ``Option.some #[expected])
        let u ← getLevel (← inferType leaf)
        let some u := u.dec | throwError "expected Type"
        let input := mkConst (ns ++ `input)
        let reached := mkConst (ns ++ `refines_reached)
        let p := (← inferType reached).getAppArgs[3]!
        let runs := mkApp4 (mkConst ``retainedHeader) input (mkConst (ns ++ `inline_closure)) p reached
        let args := (← inferType runs).getAppArgs
        let decl := mkApp (mkConst ``Closing.Input.declaration) input
        let params ← mkAppM ``Array.toList #[← mkAppM ``Signature.params
          #[← mkAppM ``Decl.toSignature #[decl]]]
        let code := mkApp (mkConst ``Closing.Input.code) input
        let witness ← if forward then do
            let (``CertiLean.Runtime.Primitives.closeCalls, #[program, base]) := p.getAppFnArgs
              | throwError "a forwarded call needs the closed program"
            pure (mkAppN (mkConst ``ImageProof.forward)
              #[base, program, params, expected, x, pre, post, code, expected, eq])
          else pure (mkAppN (mkConst ``ImageProof.project)
            #[p, params, expected, x, pre, post, code, expected, eq])
        return mkAppN (mkConst ``TreeCheck.project [u]) #[input, graph,
          args[2]!, p, runs, forest, arity,
          ← inferType leaf, leaf, field, value, ← mkEqRefl leaf, witness]
    let finish (v : Expr) : TermElabM Expr := do
      let image ← mkAppM ``ObjectArgument.image #[v]
      let fit ← mkAppM ``ObjectArgument.fits #[v]
      wrap v (mkApp2 (mkConst ``Focus.leaf) image fit) trail
    let p ← withLocalDeclD `field (← mkAppM ``ObjectArgument #[leaf]) fun v => do
      unless heap do return ← mkLambdaFVars #[v] (← finish v)
      withLocalDeclD `tag (mkConst ``Nat) fun tag =>
        withLocalDeclD `fields (mkApp (mkConst ``List [.zero]) (mkConst ``Image)) fun fields => do
          let image := mkApp2 (mkConst ``Image.ctor) tag fields
          let eq ← mkEq (← mkAppM ``ObjectArgument.image #[v]) image
          withLocalDeclD `allocated eq fun h => do
            let obj ← mkAppM ``ObjectArgument.atImage #[v, image, h]
            mkLambdaFVars #[v, tag, fields, h] (← finish obj)
    instantiateMVars p

/-- Follow a direct projection or a single call to a projection helper.
Recover the original argument by following the call's actual operand. -/
private def selection? (recording : Recording) (d : Decl .impure) :
    Option (FVarId × List Nat × Bool × Bool) := do
  let .code code := d.value | none
  if let some (arg, slots, heap) := path? code then
    guard (!slots.isEmpty)
    return (arg, slots, false, heap)
  let .let l (.return out) := code | none
  let .fap f xs := l.value | none
  guard (out == l.fvarId)
  let helper ← recording.internalized.declarations.find? (·.name == f)
  let .code body := helper.value | none
  let (x, slots, heap) ← path? body
  guard (!slots.isEmpty)
  let i ← helper.params.findIdx? (·.fvarId == x)
  let .fvar arg ← xs[i]? | none
  return (arg, slots, true, heap)

/-- Use only the refinement with the matching inline header, after checking
its complete call graph. Every other live argument is an arbitrary tree. -/
def total (spec root : Name) (recording : Recording) (result : Certified) :
    DecisionM Certified := do
  let ns := spec ++ `certified
  let env ← getEnv
  unless env.contains (ns ++ `inline_closure) && env.contains (ns ++ `refines_reached) do
    return result
  let some d := recording.internalized.declarations.find? (·.name == root) | return result
  let some (a, slots, forward, heap) := selection? recording d | return result
  let some pos := d.params.findIdx? (·.fvarId == a) | return result
  let inputs := d.params.toList.filterMap fun p =>
    if p.type.isConstOf ``lcErased then none else some TotalRepresentation.retainedTree
  withObjectTotal spec result "projectTotal"
    { runtime := .headerDispatcher, inputs, output := .retainedTree } do
      let proof ← generate spec d pos slots forward heap
      addTheorem (ns ++ `total) (← inferType proof) proof
        s!"Every represented call terminates and the returned field decodes to {spec}. \
          Ancestor scalar slots start at zero in the tree layout."

end CertiLean.Tactic.Certify.Project
