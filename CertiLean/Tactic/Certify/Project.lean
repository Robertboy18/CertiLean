/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.Spine
public import CertiLean.Tactic.Certify.Fresh
public import CertiLean.EndToEnd.Certify.Payload
public import CertiLean.Tactic.Certify.Route.Dispatch
public import CertiLean.Tactic.Certify.ScalarPath
public import CertiLean.Tactic.Certify.FieldSwitch
public import CertiLean.Tactic.Certify.Flags
public import CertiLean.Tactic.Certify.TagCases
public import CertiLean.Tactic.Certify.ProjectTest
public import CertiLean.Tactic.Certify.NestedImages
public import CertiLean.Tactic.Certify.TagPairs
public import CertiLean.Tactic.Certify.GroundSwitch

/-! # Read nested object projections from the original Lean argument -/

open CertiLean.Source.Claim

/-- Reindex the interpretation of a field across an equality cast. The image
in memory is unchanged and observation of the result remains unique. -/
@[expose] public def CertiLean.Source.Claim.ObjectArgument.transport
    {A B : Type u} {a : A} {b : B} (arg : ObjectArgument a) (same : HEq b a) :
    ObjectArgument b where
  image := arg.image
  fits := arg.fits
  rep y i := ∃ x, HEq y x ∧ arg.rep x i
  given := ⟨a, same, arg.given⟩
  unique := by
    rintro ids m n k w i y h h' ⟨x, hx, read⟩
    have e := arg.unique h h' read
    subst x
    exact eq_of_heq (hx.trans same.symm)

/-- Recover the whole result from the represented payload of an
injective projection. Erased proof fields require no slots in memory. -/
@[expose] public def CertiLean.Source.Claim.ObjectArgument.recover
    {A : Type u} {B : Type v} {a : A} (arg : ObjectArgument a)
    (b : B) (view : B → A) (inj : Function.Injective view) (agree : view b = a) :
    ObjectArgument b where
  image := arg.image
  fits := arg.fits
  rep y i := arg.rep (view y) i
  given := by rw [agree]; exact arg.given
  unique := fun h h' read => inj ((arg.unique h h' read).trans agree.symm)

/-- Equality elimination preserves the underlying field even when its
type depends on the transported index and its equality proof. -/
private theorem sameField {α : Sort u} {a b : α} (motive : (x : α) → a = x → Sort v)
    (field : motive a rfl) (h : a = b) : HEq (@Eq.rec α a motive field b h) field :=
  eqRec_heq_iff.mpr (HEq.refl _)

public meta section

namespace CertiLean.Tactic.Certify.Project
open Lean Meta Elab Compiler.LCNF CertiLean.EndToEnd Closing.Input CertiLean.Source.Claim
open Lean.Elab.Term (TermElabM)

/-- The full constructor layout and the selected object slot. -/
private structure Step where
  info : CtorInfo
  slot : Nat

/-- The source argument, the object slots followed and the shape of the
return. A helper may return the field directly or pack it once. -/
private structure Selection where
  arg : FVarId
  slots : List Nat := []
  heap : Bool := false
  pack? : Option CtorInfo := none
  forward : Bool := false

/-- Read a projection chain backwards from the value retained or packed.
The kernel validates every operand in the original code. -/
private def path? : Code .impure → Option Selection
  | .inc x _ checksRc persistent (.return y) => do
    guard (x == y)
    return { arg := x, heap := !(checksRc || persistent) }
  | .inc x _ checksRc persistent tail => do
    let path ← path? tail
    guard (path.pack?.isSome && path.slots.isEmpty && x == path.arg)
    return { path with heap := path.heap || !(checksRc || persistent) }
  | .let l (.return out) => do
    let .ctor c xs _ := l.value | none
    let [.fvar x] := xs.toList | none
    guard (out == l.fvarId && c.usize == 0 && c.ssize == 0)
    return { arg := x, pack? := some c }
  | .let l tail => do
    let .oproj i a := l.value | none
    let path ← path? tail
    guard (path.arg == l.fvarId)
    return { path with arg := a, slots := i :: path.slots }
  | _ => none

open Construction (objectSlot)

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
private def excluded? (tail : Expr) (count : Nat) (source? : Option Expr) :
    MetaM (Option Expr) :=
  forallBoundedTelescope tail (some count) fun rest _ => do
    -- For a wrapped sum, the source accessor itself may supply an erased
    -- proof that the selected constructor is impossible. Check that proof
    -- in context, including all later arguments.
    let guards ← if let some f := source? then do
        let some body ← unfoldDefinition? (mkAppN f rest) | pure #[]
        pure body.getAppArgs
      else pure #[]
    for h in rest ++ guards do
      let t ← inferType h
      unless ← isProp t do continue
      if let some dec ← observing? (mkDecide t) then
        unless ← isDefEq dec (mkConst ``Bool.false) do continue
        let contra ← mkDecideProof (mkNot t)
        let p := mkApp contra h
        if ← isDefEq (← inferType p) (mkConst ``False) then
          return some (← mkLambdaFVars rest p)
    return none

/-- When the projected type is a match on an earlier enumeration,
check every constructor and specialize later binders before reading
their fields. Independent inputs stay universally quantified. -/
private def preceding (type : Expr) (count : Nat)
    (next : Array Expr → Expr → TermElabM Expr) : TermElabM Expr := do
  let rec go (type : Expr) (before : Array Expr) : Nat → TermElabM Expr
    | 0 => next before type
    | n+1 => do
      let .forallE binder dom body bi ← whnf type | throwError "missing parameter"
      let split ← withLocalDecl binder bi dom fun x => do
        forallBoundedTelescope (body.instantiate1 x) (some n) fun _ tail => do
          let .forallE _ t _ _ := tail | return false
          let t ← whnf t
          if !t.containsFVar x.fvarId! then return false
          let some head := t.getAppFn.constName? | return false
          return !((← getEnv).find? head).any (·.isInductive)
      if split then
        if let some (.enum _ cs) ← LeanScalar.ofType? dom then
          let mut all? := none
          for c in cs.reverse do
            let v := mkConst c
            let checked ← go (body.instantiate1 v) (before.push v) n
            all? ← match all? with
              | none => pure (some checked)
              | some rest => some <$> mkAppM ``And.intro #[checked, rest]
          if let some proof := all? then return proof
      withLocalDecl binder bi dom fun x => do
        mkLambdaFVars #[x] (← go (body.instantiate1 x) (before.push x) n)
  go type #[] count

/-- Check a shared field on every constructor of a sum. The theorem has
one conjunct per constructor with all its fields quantified. A missing slot,
a different source equation on a possible branch or an indexed family stops this
rule. Single-constructor records keep the direct projection theorem. -/
private def allShapes (f : Expr) (arity pos : Nat) (slots : List Nat) (mixed : Bool)
    (finish : Array Expr → Expr → List Step → TermElabM Expr) : TermElabM Expr := do
  let each (k : Array Expr → Expr → TermElabM Expr) : TermElabM Expr := do
    if mixed then preceding (← inferType f) pos k
    else forallBoundedTelescope (← inferType f) (some pos) fun xs t => do
      mkLambdaFVars xs (← k xs t)
  each fun before type => do
    let .forallE binder dom body bi ← whnf type | throwError "no projected parameter"
    let supply (arg leaf : Expr) (trail : List Step) :=
      forallBoundedTelescope (body.instantiate1 arg) (some (arity - pos - 1)) fun rest _ => do
        let xs := before.push arg ++ rest
        unless xs.size == arity do throwError "the source and entry arities differ"
        mkLambdaFVars rest (← finish xs leaf trail)
    if slots.isEmpty then
      return ← withLocalDecl binder bi dom fun x => do
        mkLambdaFVars #[x] (← supply x x [])
    -- Erased predicates can restrict a sum to precisely the constructors
    -- carrying the selected field. Quantify over the proof in each branch.
    let t ← whnf dom
    let peel : TermElabM (Expr × Option Expr × Option Expr) := do
      let absent := (t, none, none)
      let candidate : Option (Expr × Option Expr × Option Expr) ← do
        if let (``Subtype, #[carrier, pred]) := t.getAppFnArgs then
          pure (some (carrier, some pred, none))
        else do
          let .const n levels := t.getAppFn | pure none
          let some info := (← hasTrivialStructure? n) <|> (← hasTrivialImpureStructure? n)
            | pure none
          let 1 := (← getConstInfoCtor info.ctorName).numFields | pure none
          let ctor := mkAppN (mkConst info.ctorName levels) t.getAppArgs
          let .forallE _ dom _ _ ← inferType ctor | pure none
          pure (some (dom, none, some ctor))
      let some (dom, pred, ctor) := candidate | return absent
      let carrier ← whnf dom
      let some name := carrier.getAppFn.constName? | return absent
      let some (.inductInfo ty) := (← getEnv).find? name | return absent
      if ty.numIndices == 0 && ty.ctors.length > 1 then return (carrier, pred, ctor)
      return absent
    let (t, predicate?, ctor?) ← peel
    let .const n levels := t.getAppFn | throwError "expected an inductive parameter"
    let ty ← getConstInfoInduct n
    -- For a dependent inductive, its accessor may be a recursor rather
    -- than a projection. Expose constructor arguments for reduction.
    if ty.ctors.length == 1 && (!mixed || isStructure (← getEnv) n || ty.numIndices != 0) then
      return ← withLocalDecl binder bi dom fun x => do
        let (leaf, trail) ← tracePath x slots []
        mkLambdaFVars #[x] (← supply x leaf trail)
    unless ty.numIndices == 0 && !ty.isUnsafe do throwError "expected an unindexed sum"
    let i :: steps := slots | throwError "expected a field selection"
    let mut cases? := none
    let mut live := false
    for ctor in ty.ctors.reverse do
      let head := mkAppN (mkConst ctor levels) t.getAppArgs
      let (ok, branch) ← forallTelescope (← inferType head) fun fields _ => do
        let raw := mkAppN head fields
        let check (arg : Expr) (binders : Array Expr) : TermElabM (Bool × Expr) := do
          let source? := ctor?.map fun _ => mkAppN f (before.push arg)
          if let some proof ← excluded? (body.instantiate1 arg) (arity - pos - 1) source? then
            return (false, ← mkLambdaFVars binders proof)
          let (c, j) ← objectSlot ctor i
          let some field := fields[j]? | throwError "missing field"
          let (leaf, trail) ← tracePath field steps [⟨c, i⟩]
          return (true, ← mkLambdaFVars binders (← supply arg leaf trail))
        if let some wrap := ctor? then return ← check (mkApp wrap raw) fields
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
    return proof

/-- Put a represented value at its actual slot and quantify over every other live input. -/
private def withSlots (count pos : Nat) (erased : Nat → Bool)
    (k : Expr → Expr → TermElabM Expr) (fixed : Nat → Option Expr := fun _ => none) :
    TermElabM Expr := do
  let rec fill (i : Nat) (xs : Array Expr) : TermElabM Expr := do
    if i >= count then
      k (← mkListLit (mkConst ``RootImage) (xs.toList.take pos))
        (← mkListLit (mkConst ``RootImage) (xs.toList.drop pos))
    else if i == pos then fill (i+1) xs
    else if let some root := fixed i then fill (i+1) (xs.push root)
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

/-- Strip checked casts and tests with identical branches.
The recursive check must reach the actual field of the input. -/
private partial def sameValue? (value leaf : Expr) : MetaM (Option Expr) := do
  if ← isDefEq value leaf then return some (← mkHEqRefl leaf)
  if let some rhs ← unfoldDefinition? value then
    if let (``ite, #[t, cond, dec, left, right]) := rhs.getAppFnArgs then
      if (← isDefEq left right) && (← isDefEq left leaf) then
        let eq := mkApp4 (mkConst ``ite_self rhs.getAppFn.constLevels!) t cond dec left
        return some (← mkHEqOfEq eq)
  let (``Eq.rec, #[_, _, motive, inner, _, h]) := (← whnf value).getAppFnArgs | return none
  let step ← mkAppM ``sameField #[motive, inner, h]
  let some rest ← sameValue? inner leaf | return none
  return some (← mkHEqTrans step rest)

/-- A wrapper with erased proofs can be read without constructing
fresh proofs. We check both the projected equation and injectivity. -/
private def recover? (value leaf : Expr) : TermElabM (Option (Expr × Expr)) := do
  withLocalDeclD `output (← inferType value) fun out => do
    for field in (← Retain.payloads out).toList.drop 1 do
      let view ← mkLambdaFVars #[out] field
      unless ← isDefEq (← inferType leaf) (← inferType field) do continue
      unless ← isDefEq leaf (mkApp view value) do continue
      let proof ← Retain.payloadInjection out field
      return some (view, proof)
    return none

open CertiLean.Runtime in
/-- Read the path from the source, then let the kernel check both the Lean
equation and the evaluation of the actual projection chain on the input images. -/
private def generate (spec : Name) (d : Decl .impure) (pos : Nat)
    (path : Selection) : TermElabM Expr := do
  let { slots, heap, pack?, forward, .. } := path
  let ns := spec ++ `certified
  let input := mkConst (ns ++ `input)
  let mixed := d.params.any fun p => !EmitC.Direct.isObjectType p.type
  let graph ← checkedRecord (mkApp (mkConst (if mixed then ``Mixed.Closed.mk else ``TreeCheck.mk)) input)
  let info ← getConstInfo spec
  let f := mkConst spec (info.levelParams.map Level.param)
  allShapes f d.params.size pos slots mixed fun xs leaf trail => do
    let value := mkAppN f xs
    let aligned? ← if pack?.isSome then pure (some leaf) else observing? do
      let a ← Fresh.align leaf (← inferType value)
      unless ← isDefEq a value do failure
      pure a
    let same? ← if aligned?.isSome then pure none else sameValue? value leaf
    let view? ← if aligned?.isSome || same?.isSome then pure none else recover? value leaf
    unless aligned?.isSome || same?.isSome || view?.isSome do
      throwError "the projection does not match {value}"
    let observed := aligned?.getD leaf
    let leaf := aligned?.getD value
    let packer? ← pack?.mapM fun c => do
      if mixed then throwError "expected object parameters for a packed projection"
      let token := if d.params.back?.any (·.type.isVoid) then xs.back? else none
      let pack ← Fresh.packLeaf c.name value leaf token
      unless ← isDefEq (mkApp pack leaf) value do throwError "the packed field does not match {value}"
      let tag := mkRawNatLit c.cidx
      let info := mkApp2 (mkConst ``Image.treeInfo) tag (mkRawNatLit 1)
      let ready ← mkAppM ``CtorReady #[mkConst ``RuntimeLimits.lean64, info]
      pure (tag, ← mkDecideProof (← unfoldDefinition ready), pack)
    let leaf := if let some (_, _, pack) := packer? then mkApp pack leaf else leaf
    let sig? ← if mixed then some <$> Construction.signature ns d.params xs else pure none
    let rec wrap (field x : Expr) : List Step → TermElabM Expr
      | step :: tail => surround step x fun r => wrap field r tail
      | [] => withSlots xs.size pos (fun i => d.params[i]!.type.isConstOf ``lcErased ||
          (pack?.isSome && d.params[i]!.type.isVoid) ||
          !EmitC.Direct.isObjectType d.params[i]!.type) fun pre post => do
        let arity ← mkEqRefl (mkRawNatLit xs.size)
        let forest ← mkAppM ``Focus.forest #[x, pre, post]
        let expected ← mkAppM ``ObjectArgument.image #[field]
        let field ← if let some (tag, ready, pack) := packer? then
            mkAppM ``ObjectArgument.packed #[field, tag, ready, pack]
          else pure field
        let output ← mkAppM ``ObjectArgument.image #[field]
        let eq ← mkEqRefl (← mkAppM ``Option.some #[output])
        let u ← getLevel (← inferType leaf)
        let some u := u.dec | throwError "expected Type"
        let input := mkConst (ns ++ `input)
        let reached := mkConst (ns ++ `refines_reached)
        let p := (← inferType reached).getAppArgs[3]!
        let runs := if slots.isEmpty then reached else
          mkApp4 (mkConst ``retainedHeader) input (mkConst (ns ++ `inline_closure)) p reached
        let args := (← inferType runs).getAppArgs
        if let some (mask, sig) := sig? then
          if forward then throwError "expected a direct mixed projection"
          let noneSlot := mkApp (mkConst ``Option.none [.zero]) (mkConst ``CertiLean.Runtime.Scalar)
          let keep ← mkEqRefl (← mkAppM ``Option.some #[noneSlot])
          return mkAppN (mkConst ``Mixed.project [u]) #[input, mask, args[2]!, p,
            graph, runs, sig, ← inferType leaf, leaf, field, x, pre, post, arity,
            keep, value, ← mkEqRefl leaf, eq]
        let decl := mkApp (mkConst ``Closing.Input.declaration) input
        let params ← mkAppM ``Array.toList #[← mkAppM ``Signature.params
          #[← mkAppM ``Decl.toSignature #[decl]]]
        let code := mkApp (mkConst ``Closing.Input.code) input
        let witness ← if forward then do
            let (``CertiLean.Runtime.Primitives.closeCalls, #[program, base]) := p.getAppFnArgs
              | throwError "a forwarded call needs the closed program"
            let rule := if packer?.isSome then ``ImageProof.forwardPack else ``ImageProof.forward
            pure (mkAppN (mkConst rule)
              #[base, program, params, expected, x, pre, post, code, output, eq])
          else
            let rule := if packer?.isSome then ``ImageProof.pack else ``ImageProof.project
            pure (mkAppN (mkConst rule) #[p, params, expected, x, pre, post, code, output, eq])
        return mkAppN (mkConst ``TreeCheck.project [u]) #[input, graph,
          args[2]!, p, runs, forest, arity,
          ← inferType leaf, leaf, field, value, ← mkEqRefl leaf, witness]
    let finish (v : Expr) : TermElabM Expr := do
      let v ← if let some h := same? then mkAppM ``ObjectArgument.transport #[v, h]
        else if let some (view, inj) := view? then
          mkAppM ``ObjectArgument.recover #[v, value, view, inj, ← mkEqRefl observed]
        else pure v
      let image ← mkAppM ``ObjectArgument.image #[v]
      let fit ← mkAppM ``ObjectArgument.fits #[v]
      wrap v (mkApp2 (mkConst ``Focus.leaf) image fit) trail
    let p ← Fresh.withArgument `field observed heap finish
    instantiateMVars p

/-- Switches may return existing fields, constructor trees or immediate naturals.
The dispatch theorem checks the selected alternative again on every input image. -/
private def switch? (recording : Recording) (d : Decl .impure) :
    Option (Nat × Construction.Body × Cases .impure) := do
  let body ← Construction.body? recording d
  let .cases c := body.code | none
  guard (d.params.all fun p => EmitC.Direct.isObjectType p.type && !p.type.isVoid)
  let i ← body.params.findIdx? (·.fvarId == c.discr)
  let some pos ← body.args[i]? | none
  if body.worker?.isSome then
    guard (c.alts.all fun alt => (body.output? alt.getCode).isSome)
    return (pos, body, c)
  guard (c.alts.all fun alt => match alt.getCode with
    | .return _ | .inc _ _ _ _ (.return _) => true
    | .let l tail => match l.value, tail with
      | .oproj _ a, .inc .. => a == c.discr
      | .oproj _ a, .return .. => a == c.discr
      | .lit (.nat _), .return .. => true
      | _, _ => (body.output? alt.getCode).isSome
    | _ => (body.output? alt.getCode).isSome)
  return (pos, body, c)

/-- Descend through wrappers whose first field is the only runtime data.
Every additional field must be a proof when the wrapper is rebuilt.
A spine traversal on a quotient needs the whole representative, with
no case split on its root. -/
private partial def branches (dom : Expr)
    (k : Name → Array Expr → Expr → TermElabM Expr) (representative := false) : TermElabM Expr := do
  let t ← whnf dom
  let .const n levels := t.getAppFn | throwError "expected an inductive type"
  if n == ``Quot then
    let #[carrier, relation] := t.getAppArgs | throwError "invalid quotient"
    let mk := mkApp2 (mkConst ``Quot.mk levels) carrier relation
    if representative then
      return ← withLocalDeclD `rep carrier fun r => do
        mkLambdaFVars #[r] (← k ``Quot.mk #[r] (mkApp mk r))
    return ← branches carrier fun ctor fields arg => k ctor fields (mkApp mk arg)
  let ty ← getConstInfoInduct n
  unless ty.numIndices == 0 && !ty.isUnsafe do throwError "expected an unindexed sum"
  let constructor (name : Name) := mkAppN (mkConst name levels) t.getAppArgs
  if let some info := (← hasTrivialStructure? n) <|> (← hasTrivialImpureStructure? n) then
    let mk := constructor info.ctorName
    let .forallE _ first _ _ ← inferType mk | throwError "missing wrapper field"
    return ← branches first (representative := representative) fun ctor fields arg => do
      let v := mkApp mk arg
      forallTelescope (← inferType v) fun rest _ => do
        unless ← rest.allM (fun x => do isProp (← inferType x)) do
          throwError "wrapper retains more than one field"
        mkLambdaFVars rest (← k ctor fields (mkAppN v rest))
  if representative then throwError "expected a quotient wrapper"
  let mut all? := none
  for ctor in ty.ctors.reverse do
    let head := constructor ctor
    let branch ← forallTelescope (← inferType head) fun fields _ => do
      mkLambdaFVars fields (← k ctor fields (mkAppN head fields))
    all? ← match all? with
      | none => pure (some branch)
      | some rest => some <$> mkAppM ``And.intro #[branch, rest]
  let some proof := all? | throwError "empty switch"
  return proof

private def insertRoot (pre x post : Expr) : MetaM Expr := do
  mkAppM ``List.append #[pre, ← mkAppM ``List.cons #[x, post]]

open CertiLean.Runtime in
/-- Build the selected argument and result images. Unread fields are arbitrary,
while the returned slot has the representation of its source field. -/
private def images (d : Decl .impure) (c : Cases .impure) (ctor : Name) (fields xs : Array Expr)
    (k : Expr → Expr → Expr → Option Nat → TermElabM Expr) : TermElabM Expr := do
  let info := (← getCtorLayout ctor).ctorInfo
  let tag := mkRawNatLit info.cidx
  let limits := mkConst ``RuntimeLimits.lean64
  let small (n : Expr) := do
    mkDecideProof (← mkAppM ``LT.lt #[n, mkApp (mkConst ``smallNatBound) limits])
  let parent (children : Expr) := do
    let sz := mkRawNatLit info.size
    let ready ← mkAppM ``CtorReady #[limits, ← mkAppM ``Image.treeInfo #[tag, sz]]
    let ok ← mkDecideProof (← unfoldDefinition ready)
    return mkApp3 (mkConst ``Dispatch.parentRoot) tag children ok
  unless info.ssize == 0 && info.usize == 0 do throwError "expected object fields only"
  let whole (finish : Expr → TermElabM Expr) : TermElabM Expr := do
    if info.isScalar then finish (mkApp2 (mkConst ``Dispatch.taggedRoot) tag (← small tag))
    else withSlots info.size info.size (fun _ => false) fun children _ => do
      finish (← parent children)
  let some alt := selectAlt? info.cidx c.alts.toList | throwError "missing alternative"
  let .let l _ := alt | do
    let .return y := (match alt with | .inc _ _ _ _ tail => tail | _ => alt)
      | throwError "expected a parameter return"
    let some i := d.params.findIdx? (·.fvarId == y) | throwError "missing return parameter"
    let leaf := xs[i]!
    whole fun root => do
      withLocalDeclD `returned (← mkAppM ``ObjectArgument #[leaf]) fun out => do
        if y != c.discr then return ← mkLambdaFVars #[out] (← k root leaf out (some i))
        -- Returning the scrutinized object requires a representation at this
        -- exact image. Keep the decoder and its uniqueness proof unchanged.
        let image ← mkAppM ``Subtype.val #[root]
        let eq ← mkEq (← mkAppM ``ObjectArgument.image #[out]) image
        withLocalDeclD `layout eq fun h => do
          let obj ← mkAppM ``ObjectArgument.atImage #[out, image, h]
          mkLambdaFVars #[out, h] (← k root leaf obj none)
  match l.value with
  | .lit (.nat n) =>
    let v := mkRawNatLit n
    let out := mkApp2 (mkConst ``Dispatch.natOutput) v (← small v)
    whole fun root => k root v out none
  | .oproj slot _ =>
    let (_, j) ← objectSlot ctor slot
    let leaf := fields[j]!
    withLocalDeclD `field (← mkAppM ``ObjectArgument #[leaf]) fun out => do
      mkLambdaFVars #[out] (← withSlots info.size slot (fun _ => false) fun pre post => do
        let children ← insertRoot pre (← mkAppM ``ObjectArgument.root #[out]) post
        k (← parent children) leaf out none)
  | _ => throwError "unrecognized switch alternative"

/-- An omitted constructor with a contradictory equality field has no
source values. Return an explicit proof of false for that telescope.
No discriminant may be omitted merely because the worker lacks an arm. -/
private def impossible? (fields : Array Expr) : MetaM (Option Expr) := do
  for field in fields do
    let some (_, left, right) := (← whnf (← inferType field)).eq? | continue
    let some a := (← whnf left).getAppFn.constName? | continue
    let some b := (← whnf right).getAppFn.constName? | continue
    let some (.ctorInfo x) := (← getEnv).find? a | continue
    let some (.ctorInfo y) := (← getEnv).find? b | continue
    unless x.induct == y.induct && x.cidx != y.cidx do continue
    let absurd ← mkNoConfusion (mkConst ``False) field
    if ← isDefEq (← inferType absurd) (mkConst ``False) then return some absurd
  return none

/-- Quantify over the fields of every constructor. The kernel checks the
source equation independently of the selected runtime branch and layout. -/
private def dispatch (spec : Name) (d : Decl .impure) (pos : Nat) (view : Construction.Body)
    (c : Cases .impure) : TermElabM Expr := do
  let ns := spec ++ `certified
  let graph ← checkedRecord (mkApp (mkConst ``Mixed.Closed.mk) (mkConst (ns ++ `input)))
  let f := mkConst spec ((← getConstInfo spec).levelParams.map Level.param)
  let input := mkConst (ns ++ `input)
  let reached := mkConst (ns ++ `refines_reached)
  let args := (← inferType reached).getAppArgs
  let p := args[3]!
  let yes ← mkEqRefl (mkConst ``Bool.true)
  let header := #[input, mkConst (ns ++ `inline_closure), p, args[8]!, reached]
  let runs := if view.worker?.isSome then mkAppN (mkConst ``Dispatch.reachedHeader) header
    else mkAppN (mkConst ``Dispatch.header) (header.push yes)
  let lit ← mkEqRefl (mkApp (mkConst ``CertiLean.Runtime.LiteralEvaluation)
    (mkConst ``RuntimeLimits.lean64))
  let (mask, sig) ← Construction.signature ns d.params #[]
  let arity ← mkEqRefl (mkRawNatLit d.params.size)
  forallBoundedTelescope (← inferType f) (some pos) fun before type => do
    let .forallE _ dom body _ := type | throwError "missing discriminant"
    mkLambdaFVars before (← branches dom fun ctor fields arg => do
      forallBoundedTelescope (body.instantiate1 arg) (some (d.params.size - pos - 1)) fun rest _ => do
        let xs := before.push arg ++ rest
        unless xs.size == d.params.size do throwError "source arity mismatch"
        let value := mkAppN f xs
        let finish (roots leaf out : Expr) : MetaM Expr := do
          let some u := (← getLevel (← inferType leaf)).dec | throwError "expected data"
          let eq ← mkEqRefl (← mkAppM ``Option.some #[← mkAppM ``ObjectArgument.image #[out]])
          let .code body := d.value | throwError "expected the entry body"
          return mkAppN (mkConst ``Dispatch.total [u])
            #[input, p, mkConst (ns ++ `shapes), graph, runs, lit, roots, arity, sig, yes,
              ← inferType leaf, leaf, out, value, ← mkEqRefl leaf, mkRawNatLit (body.size + 1), eq]
        let info ← Construction.inputLayout ctor
        let some code := selectAlt? info.cidx c.alts.toList | do
          let some absent ← impossible? fields | throwError "missing alternative"
          return ← mkLambdaFVars rest absent
        let mixed := info.usize != 0 || info.ssize != 0
        if let some (tree, heap) := view.output? code mixed then
          let known ← Construction.alternative pos ctor fields
          let views ← Construction.needsViews xs (tree.paths ++ heap) (some known)
          return ← mkLambdaFVars rest (← Construction.withInputs Fresh.withArgument d.params xs
            tree.paths heap (known? := some known) (views := views) fun vs roots => do
              let out ← Fresh.represent tree vs value none
              if views then
                let ids := (← inferType runs).getAppArgs[2]!
                return ← view.mixed ns mask ids p graph runs sig roots out value true
              let inputs ← mkListLit (mkConst ``RootImage) roots.toList
              let proof ← view.evidence ns p roots inputs out
              let some u := (← getLevel (← inferType value)).dec | throwError "expected data"
              return mkAppN (mkConst ``Dispatch.checkedImage [u])
                #[input, p, mkConst (ns ++ `shapes), graph, runs, inputs, arity, sig, yes,
                  ← inferType value, value, out, value, ← mkEqRefl value, proof])
        mkLambdaFVars rest (← images d c ctor fields xs fun root leaf out parameter? => do
          let fixed ← mkAppM ``ObjectArgument.root #[out]
          withSlots xs.size pos (fun i => d.params[i]!.type.isConstOf ``lcErased)
              (fixed := fun i => if parameter? == some i then some fixed else none) fun pre post => do
            finish (← insertRoot pre root post) leaf out))

/-- The source and worker may have different arities. Only the represented
root and optional fallback reach the worker. The outer ABI retains every input. -/
private def descend (spec : Name) (d : Decl .impure) (c : Descent.Candidate) :
    TermElabM Expr := do
  let ns := spec ++ `certified
  let graph ← checkedRecord (mkApp (mkConst ``Mixed.Closed.mk) (mkConst (ns ++ `input)))
  let f := mkConst spec ((← getConstInfo spec).levelParams.map Level.param)
  let (_, sig) ← Construction.signature ns d.params #[]
  let arity ← mkEqRefl (mkRawNatLit d.params.size)
  forallBoundedTelescope (← inferType f) (some d.params.size) fun xs _ => do
    unless xs.size == d.params.size do throwError "source arity mismatch"
    let roots (root : Expr) (fallback? : Option Expr) (k : Expr → TermElabM Expr) :=
      withSlots xs.size c.pos (fun i => d.params[i]!.type.isConstOf ``lcErased)
        (fixed := fun i => if c.fallback? == some i then fallback? else none)
        fun pre post => do k (← insertRoot pre root post)
    let value := mkAppN f xs
    let prove (call agree : Expr) :=
      Descent.prove ns c value call agree graph sig arity objectSlot roots
    if let some call ← observing? (Descent.source c.source value) then
      return ← mkLambdaFVars xs (← prove call (← mkEqRefl value))
    let x := xs[c.pos]!
    let proof? ← if c.fallback?.isSome || c.optional then pure none else do
      let some h := xs[c.pos + 1]? | throwError "missing nonempty proof"
      pure (some h)
    let select ← mkLambdaFVars (#[x] ++ proof?.toArray) value
    mkLambdaFVars xs (← branches (← inferType x) (representative := true) fun _ _ y => do
      withLocalDeclD `represents (← mkEq y x) fun e => do
        let agree ← if let some h := proof? then mkAppM ``Spine.representative #[select, h, e]
          else mkCongrArg select e
        let some (_, lhs, _) := (← inferType agree).eq? | throwError "expected equality"
        mkLambdaFVars #[e] (← prove (← Descent.source c.source lhs) agree))

/-- Follow a direct projection or a single call to a projection helper.
Recover the original argument by following the call's actual operand. -/
private def selection? (recording : Recording) (d : Decl .impure) :
    Option Selection := do
  let .code code := d.value | none
  if let some path := path? code then
    guard (path.pack?.isNone || !path.slots.isEmpty)
    return path
  let .let l (.return out) := code | none
  let .fap f xs := l.value | none
  guard (out == l.fvarId)
  let helper ← recording.internalized.declarations.find? (·.name == f)
  let .code body := helper.value | none
  let path ← path? body
  guard (!path.slots.isEmpty)
  let i ← helper.params.findIdx? (·.fvarId == path.arg)
  let .fvar arg ← xs[i]? | none
  return { path with arg, forward := true }

/-- Use the reached refinement after checking its call graph. Projection
steps use the matching inline header. Other arguments are arbitrary trees
at object slots and encoded Lean values at scalar slots. -/
def total (spec root : Name) (recording : Recording) (result : Certified) :
    DecisionM Certified := do
  let ns := spec ++ `certified
  let env ← getEnv
  let some d := recording.internalized.declarations.find? (·.name == root) | return result
  let result ← ScalarPath.total (fun dom k => branches dom k) spec d result
  let result ← ScalarPath.fieldSwitch (fun dom k => branches dom k) Construction.signature spec d result
  let result ← BooleanFields.total spec d result
  let result ← TagCases.total spec d result
  let result ← GroundBranches.total spec d recording result
  let result ← Projected.total Construction.signature spec d recording result
  let result ← RecordTests.total spec d recording result
  let result ← NestedImages.total spec d recording result
  let result ← TagPairs.total spec d recording result
  if result.total?.isSome || !env.contains (ns ++ `refines_reached) then return result
  if env.contains (ns ++ `shapes) && env.contains (ns ++ `inline_closure) then
    let selected? := if let some (pos, body, c) := switch? recording d then
        some ("dispatchTotal", dispatch spec d pos body c,
          s!"Each constructor branch terminates on represented inputs and returns {spec}. \
            The source layout initializes unread \
            scalar slots to zero. These projections only read object fields.")
      else if let some c := Descent.candidate? recording d then
        some ("spineTotal", descend spec d c,
          s!"Each represented spine terminates and returns {spec}.")
      else none
    if let some (phase, generate, doc) := selected? then
      let inputs := d.params.toList.filterMap fun p =>
        if p.type.isConstOf ``lcErased then none else some TotalRepresentation.retainedTree
      return ← withObjectTotal spec result phase
        { runtime := .headerDispatcher, inputs, output := .retainedTree } do
          let proof ← generate
          addTheorem (ns ++ `total) (← inferType proof) proof doc
  let some path := selection? recording d | return result
  let { arg := a, slots, pack?, .. } := path
  unless slots.isEmpty || env.contains (ns ++ `inline_closure) do return result
  let some pos := d.params.findIdx? (·.fvarId == a) | return result
  let inputs := d.params.toList.filterMap fun p =>
    if p.type.isConstOf ``lcErased || (pack?.isSome && p.type.isVoid) then none
    else if EmitC.Direct.isObjectType p.type then some TotalRepresentation.retainedTree
    else some TotalRepresentation.scalar
  withObjectTotal spec result "projectTotal"
    { runtime := if slots.isEmpty then .dispatcher else .headerDispatcher,
      inputs, output := .retainedTree } do
      let proof ← generate spec d pos path
      addTheorem (ns ++ `total) (← inferType proof) proof
        s!"Every represented call terminates and the returned object decodes to {spec}. \
          The source layout initializes unread ancestor scalar slots to zero."

end CertiLean.Tactic.Certify.Project
