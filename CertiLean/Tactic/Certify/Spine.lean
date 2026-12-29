/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.Fresh
public import CertiLean.Tactic.Certify.Route.Spine

/-! # Synthesize a spine layout and discharge the source and loop equations -/

public meta section
namespace CertiLean.Tactic.Certify.Descent
open Lean Meta Elab Compiler.LCNF CertiLean.Source.Claim CertiLean.Runtime
open CertiLean.EndToEnd
open Lean.Elab.Term (TermElabM)

/-- A recursive worker that tests a child and returns a sibling
on the terminal branch. All details are rechecked by `Spine.Checks`. -/
structure Candidate where
  pos : Nat
  worker : Name
  source : Name
  child : Nat
  key : Nat
  second? : Option Nat
  fuel : Nat
  fallback? : Option Nat
  optional : Bool
  heapFallback : Bool

/-- Account for retains between projection and constructor allocation. -/
private def afterRetains : Code .impure → Code .impure
  | .inc _ _ _ _ next => afterRetains next
  | other => other

/-- Recover the order in which the projected fields reach the constructor.
The second projection may appear before the first one in the body. -/
private def columns? (code : Code .impure) : Option (Nat × Option Nat) := do
  let .let a rest := code | none
  let .oproj i _ := a.value | none
  let .let b next := afterRetains rest | return (i, none)
  let .oproj j _ := b.value | return (i, none)
  let .let ctor _ := afterRetains next | none
  let .ctor _ args := ctor.value | none
  let [.fvar x, .fvar y] := args.toList | none
  if x == a.fvarId && y == b.fvarId then return (i, some j)
  guard (x == b.fvarId && y == a.fvarId)
  return (j, some i)

/-- Find candidate slots in the impure declaration, without inspecting
the names of the library functions or the tags of their constructors. -/
def candidate? (recording : Recording) (d : Decl .impure) : Option Candidate := do
  guard (d.params.all fun p => EmitC.Direct.isObjectType p.type && !p.type.isVoid)
  let .code (.let l (.return y)) := d.value | none
  let .fap worker args := l.value | none
  let .fvar root :: rest := args.toList | none
  let fallback? ← match rest with
    | [] => some none
    | [.fvar arg] => some <$> d.params.findIdx? (·.fvarId == arg)
    | _ => none
  guard (l.fvarId == y)
  let pos ← d.params.findIdx? (·.fvarId == root)
  let .str source "_redArg" := worker | none
  let helper ← recording.internalized.declarations.find? (·.name == worker)
  guard (helper.params.size == args.size)
  let .code body := helper.value | none
  let heapFallback := match helper.params[1]?, body with
    | some p, .cases c => c.alts.any fun alt => match alt.getCode with
      | .inc x _ false false _ => x == p.fvarId
      | _ => false
    | _, _ => false
  let fuel := body.size + 1
  let optional := fallback?.isNone && (body matches .cases ..)
  let body ← if fallback?.isSome || optional then do
      let .cases cases := body | none
      cases.alts.findSome? fun alt => match alt.getCode with
        | .let _ (.cases _) => some alt.getCode
        | _ => none
    else some body
  let .let step (.cases split) := body | none
  let .oproj child _ := step.value | none
  guard (step.fvarId == split.discr)
  let (key, second?) ← split.alts.findSome? fun alt => columns? alt.getCode
  guard (key != child && second? != some child && second? != some key)
  return { pos, worker, source, child, key, second?, fuel, fallback?, optional, heapFallback }

/-- Bundle the other source fields in a dependent tuple. This lets the
type of a value depend on a key stored in the same constructor. -/
private def tuple : List Expr → MetaM Expr
  | [] => pure (mkConst ``Unit)
  | x :: xs => do mkAppM ``Sigma #[← mkLambdaFVars #[x] (← tuple xs)]

/-- Fill a proof field of a constructor, quantifying over exactly the
binders in the field's type. -/
private def supply (app : Expr) (k : Expr → MetaM Expr) : MetaM Expr := do
  let .forallE _ domain _ _ ← inferType app | throwError "no remaining proof fields"
  let proof ← forallTelescope domain fun xs target => do
    mkLambdaFVars xs (← k target)
  return mkApp app proof

/-- Constructor disjointness for list nonemptiness, or a tag comparison
that already reduces to a reflexive equation. -/
private def nonempty (type : Expr) : MetaM Expr := do
  let target ← whnf type
  if target.isConstOf ``True then return mkConst ``True.intro
  if let some (_, _, rhs) := target.eq? then return ← mkEqRefl rhs
  let .forallE n dom _ _ := target | throwError "unsupported nonempty predicate {type}"
  withLocalDeclD n dom fun h => do
    mkLambdaFVars #[h] (← mkNoConfusion (mkConst ``False) h)

/-- Use the declaration's own equations. An additional premise is accepted
only if it is the already verified constructor test. -/
private def sourceStep (f : Name) (target : Expr) : MetaM Expr := do
  let goal ← mkFreshExprSyntheticOpaqueMVar target
  if (← observing? goal.mvarId!.refl).isSome then return ← instantiateMVars goal
  let some eqns ← getEqnsFor? f | throwError "no source equations for {f}"
  for name in eqns do
    if let some proof ← observing? do
      let goals ← goal.mvarId!.apply (← mkConstWithFreshMVarLevels name)
      for g in goals do g.assign (← nonempty (← g.getType))
      let e ← instantiateMVars goal
      if e.hasExprMVar then failure
      pure e
    then return proof
  throwError "no equation for {target}"

/-- Make a frame from all constructor arguments except the child. -/
private def constructors (ctor : Expr) (child key : Nat) (second? : Option Nat)
    (result : Expr) : MetaM (Expr × Expr × Expr) := do
  forallTelescope (← inferType ctor) fun fields t => do
    unless child < fields.size && key < fields.size do throwError "unknown field"
    let frame ← tuple (fields.eraseIdxIfInBounds child).toList
    withLocalDeclD `node frame fun x => withLocalDeclD `tail t fun xs => do
      let mut args := #[]
      let mut tuple := x
      for i in [:fields.size] do
        if child == i then args := args.push xs else
          args := args.push (mkProj ``Sigma 0 tuple)
          tuple := mkProj ``Sigma 1 tuple
      let chosen ← if let some j := second? then do
          let some other := args[j]? | throwError "missing second field"
          let ty ← whnf result
          let .const name levels := ty.getAppFn | throwError "expected a pair"
          let ctor ← if name == ``Prod then pure ``Prod.mk
            else if name == ``Sigma then pure ``Sigma.mk
            else throwError "expected a product or dependent pair"
          pure (mkApp2 (mkAppN (mkConst ctor levels) ty.getAppArgs) args[key]! other)
        else pure args[key]!
      return (frame, ← mkLambdaFVars #[x, xs] (mkAppN ctor args),
        ← mkLambdaFVars #[x] chosen)

open CertiLean.Simulation.Concrete.Heap

/-- Read recursive object positions from field types. -/
private def recursiveSlots (ctor : Expr) : MetaM (List Nat) := do
  let some name := ctor.getAppFn.constName? | throwError "expected a constructor"
  let info ← getCtorLayout name
  forallTelescope (← inferType ctor) fun fields tree => do
    let mut slots := []
    for i in [:fields.size] do
      if ← isDefEq tree (← inferType fields[i]!) then
        let some (.object j _) := info.fieldInfo[i]?
          | throwError "expected a recursive object field"
        slots := j :: slots
    return slots.reverse

/-- Preserve recursive shape on the uninspected branches as required by
the checked Clight refinement. Sibling keys and other data are arbitrary. -/
private def layout (empty node : CtorInfo) (child key : Nat) (second? : Option Nat)
    (indices : List Nat)
    (format : Expr) : MetaM Expr := do
  let limits := mkConst ``RuntimeLimits.lean64
  let emptyTag := mkRawNatLit empty.cidx
  let small ← mkDecideProof (← mkAppM ``LT.lt #[emptyTag, mkConst ``UInt32.size])
  let describe (c : CtorInfo) := mkApp4 (mkConst ``ConstructorLayout.mk) (mkRawNatLit c.cidx)
    (mkRawNatLit c.size) (mkRawNatLit c.usize) (mkRawNatLit c.ssize)
  let entries := if empty.cidx < node.cidx then [empty, node] else [node, empty]
  let ls ← mkListLit (mkConst ``ConstructorLayout) (entries.map describe)
  let js ← mkListLit (mkConst ``Nat) (indices.map mkRawNatLit)
  let shape := mkApp2 (mkConst ``Spine.Shape.mk) ls js
  let nil := mkApp3 (mkConst ``Spine.Root.leaf) shape emptyTag small
  let root := mkConst ``RootImage
  let branch := mkApp (mkConst ``Spine.Root) shape
  let mut others := mkConst ``Unit
  for i in (Array.range node.size).reverse do
    unless i == key || i == child || second? == some i do
      let ty := if indices.contains i then branch else root
      others ← mkAppM ``Prod #[ty, others]
  let columns ← if second?.isSome then mkAppM ``Prod #[root, root] else pure root
  let wrap ← withLocalDeclD `extra others fun xs =>
    withLocalDeclD `key columns fun k => withLocalDeclD `next branch fun t => do
      let mut fields := #[]
      let mut rest := xs
      for i in [:node.size] do
        if i == key then
          fields := fields.push (if second?.isSome then mkProj ``Prod 0 k else k)
        else if second? == some i then fields := fields.push (mkProj ``Prod 1 k)
        else if i == child then fields := fields.push t
        else
          fields := fields.push (mkProj ``Prod 0 rest)
          rest := mkProj ``Prod 1 rest
      let sz := mkRawNatLit node.size
      let mut data := mkApp2 (mkConst ``Spine.Fields.nil) shape sz
      for i in (Array.range node.size).reverse do
        let idx := mkRawNatLit i
        if indices.contains i then
          data := mkApp4 (mkConst ``Spine.Fields.child) shape idx fields[i]! data
        else
          let h ← mkDecideProof (mkNot (← mkAppM ``Membership.mem #[js, idx]))
          data := mkApp5 (mkConst ``Spine.Fields.data) shape idx fields[i]! data h
      let tag := mkRawNatLit node.cidx
      let info := mkApp2 (mkConst ``Image.treeInfo) tag sz
      let ready ← mkAppM ``CtorReady #[limits, info]
      let ok ← mkDecideProof (← unfoldDefinition ready)
      let valid ← mkDecideProof (← mkAppM ``Membership.mem #[ls, describe node])
      mkLambdaFVars #[xs, k, t] (mkApp5 (mkConst ``Spine.Root.node) shape tag data ok valid)
  return mkApp5 (mkConst ``Spine.Layout.mk) shape format others nil wrap

/-- Peel reducible wrappers until reaching the original recursive call.
Its last runtime arguments are the tree and any forwarded fallback. -/
partial def source (target : Name) (value : Expr) (seen : List Name := []) : MetaM Expr := do
  let value := (← whnfCore value).consumeMData
  let some head := value.getAppFn.constName? | throwError "no call of {target}"
  if head == target then return value
  if seen.contains head then throwError "cyclic wrapper around {target}"
  let some body ← unfoldDefinition? value | throwError "no call of {target}"
  source target body (head :: seen)

private def levelOf (type : Expr) : MetaM Level := do
  let some u := (← getLevel type).dec | throwError "expected data"
  return u

/-- Construct the source schema and discharge its three equations. -/
private def schema (c : Candidate) (call : Expr)
    (slot : Name → Nat → MetaM (CtorInfo × Nat)) :
    MetaM (Expr × Expr × Expr × Expr × List Level) := do
  let args := call.getAppArgs
  let some h := args.back? | throwError "missing argument"
  let some t := (if c.optional then args else args.pop).back?
    | throwError "missing structural argument"
  let select := if c.optional then call.appFn! else call.appFn!.appFn!
  let .forallE _ tree rest _ ← inferType select | throwError "expected a function"
  let (valid, select, h) ← withLocalDeclD `tree tree fun x => do
    if c.fallback?.isSome || c.optional then
      let valid ← mkLambdaFVars #[x] (mkConst ``True)
      let sel ← withLocalDeclD `trivial (mkConst ``True) fun ok =>
        mkLambdaFVars #[x, ok] (if c.optional then mkApp select x else mkApp2 select x h)
      return (valid, sel, mkConst ``True.intro)
    let .forallE _ domain _ _ := rest.instantiate1 x | throwError "missing domain"
    unless ← isProp domain do throwError "expected a predicate"
    return (← mkLambdaFVars #[x] domain, select, h)
  let keyTy ← inferType call
  let ty ← whnf tree
  let .const n levels := ty.getAppFn | throwError "expected an inductive object"
  let [first, second] := (← getConstInfoInduct n).ctors | throwError "expected two constructors"
  let (leaf, node) := if (← getConstInfoCtor first).numFields == 0 then
      (first, second) else (second, first)
  let nil := (← getCtorLayout leaf).ctorInfo
  let (info, child) ← slot node c.child
  let (_, key) ← slot node c.key
  unless nil.isScalar && info.ssize == 0 && info.usize == 0 &&
      (← getConstInfoCtor node).numFields == info.size do throwError "expected object fields"
  let applied (name : Name) := mkAppN (mkConst name levels) ty.getAppArgs
  let second? ← c.second?.mapM fun j => do pure (← slot node j).2
  let payload ← if c.optional then do
      let (``Option, #[ty]) := (← whnf keyTy).getAppFnArgs | throwError "expected an option"
      pure ty
    else pure keyTy
  let (frame, insert, key) ← constructors (applied node) child key second? payload
  let format := mkConst (if second?.isSome then ``Spine.Format.pair else ``Spine.Format.single)
  let (key, format) ← if c.optional then do
      let key ← withLocalDeclD `field frame fun x => do
        mkLambdaFVars #[x] (← mkAppM ``Option.some #[mkApp key x])
      pure (key, mkApp (mkConst ``Spine.Format.optional) format)
    else pure (key, format)
  let levels ← [keyTy, frame, tree].mapM levelOf
  let S := mkAppN (mkConst ``Spine.Spec.mk levels) #[keyTy, frame, tree, applied leaf,
    insert, key, valid, select]
  let S ← supply S nonempty
  let S ← supply S (sourceStep c.source)
  let S ← supply S (sourceStep c.source)
  return (S, ← layout nil info c.child c.key c.second? (← recursiveSlots (applied node)) format, t, h, levels)

/-- Supply reflexivity at the reduced right-hand side. The kernel tests
the actual impure code, including all parameter and projection indices. -/
private def reduction (type : Expr) : MetaM Expr := do
  let type ← whnf type
  if type.isConstOf ``True then return mkConst ``True.intro
  let some (_, _, rhs) := type.eq? | throwError "expected a reduction equation"
  mkEqRefl rhs

/-- Build the proof for all paths representing the actual Lean argument.
The entry code, callee membership and both worker equations are checked
against the declaration in the closed program. -/
def prove (ns : Name) (c : Candidate) (value call agree graph sig arity : Expr)
    (slot : Name → Nat → MetaM (CtorInfo × Nat))
    (roots : Expr → Option Expr → (Expr → TermElabM Expr) → TermElabM Expr) : TermElabM Expr := do
  let (S, l, t, h, levels) ← schema c call slot
  let #[a, frame, tree] := (← inferType S).getAppArgs | throwError "unexpected schema"
  let reached := mkConst (ns ++ `refines_reached)
  let p := (← inferType reached).getAppArgs[3]!
  let (``CertiLean.Runtime.Primitives.closeCalls, #[members, base]) := p.getAppFnArgs
    | throwError "expected a closed program"
  let sub := ns ++ `callee ++ c.worker
  let d := mkConst (sub ++ `declaration)
  let code := mkConst (sub ++ `code)
  let fuel := mkRawNatLit c.fuel
  let dt ← inferType d
  let member := mkApp3 (mkConst ``List.Mem.head [.zero]) dt d (← mkListLit dt [])
  let body ← mkEqRefl (← mkAppM ``DeclValue.code #[code])
  let finish (f : Expr) (arg? : Option Expr) : TermElabM Expr := do
    let path := mkAppN (mkConst ``Spine.Visit levels) #[a, frame, tree, l, S, f, t]
    let params ← mkEqRefl (mkRawNatLit (if arg?.isSome then 2 else 1))
    let img ← mkAppM ``Spine.Fallback.image #[f]
    let baseCase ← mkAppM ``Spine.Fallback.base #[f]
    let checks ← supply (mkApp6 (mkConst ``Spine.Checks.mk) l d code fuel img baseCase) reduction
    let checks ← supply checks reduction
    let checks ← supply checks reduction
    withLocalDeclD `path path fun x => do
      let root ← mkAppM ``Spine.Visit.root #[x]
      let shapes ← mkAppM ``And.intro #[← mkAppM ``Spine.Root.tree #[root], mkConst ``True.intro]
      let root ← mkAppM ``Spine.Root.object #[root]
      let actual ← mkAppM ``List.cons
        #[← mkAppM ``Subtype.val #[root], ← mkAppM ``Option.toList #[img]]
      let exit ← mkAppM ``Traversal.Exit.invoke #[toExpr c.worker, actual]
      let entry ← mkEqRefl (← mkAppM ``Option.some #[exit])
      mkLambdaFVars #[x] (← roots root arg? fun args => do
        return mkAppN (mkConst ``Spine.total levels)
          #[mkConst (ns ++ `input), base, members, mkConst (ns ++ `shapes), graph,
            mkConst (ns ++ `inline_closure), reached, args, arity, sig, shapes,
            a, frame, tree, l, S, t, f, x, h, value, agree,
            d, code, fuel, member, body, params, checks, entry])
  if c.optional then
    let (``Option, #[ty]) := (← whnf a).getAppFnArgs | throwError "expected an option result"
    let arg ← mkAppOptM ``Option.none #[some ty]
    let obj ← mkAppM ``ObjectArgument.none #[ty]
    let f := mkAppN (mkConst ``Spine.Fallback.present levels)
      #[a, frame, tree, S, mkConst ``Bool.false, arg, obj, h]
    return ← finish (← supply f (sourceStep c.source)) none
  if c.fallback?.isNone then
    return ← finish (mkApp4 (mkConst ``Spine.Fallback.absent levels) a frame tree S) none
  let arg := call.appArg!
  Fresh.withArgument `fallback arg c.heapFallback fun obj => do
    let f := mkAppN (mkConst ``Spine.Fallback.present levels)
      #[a, frame, tree, S, mkConst ``Bool.true, arg, obj, h]
    let f ← supply f (sourceStep c.source)
    finish f (some (← mkAppM ``ObjectArgument.root #[obj]))

end CertiLean.Tactic.Certify.Descent
