/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.Discharge
public import CertiLean.Tactic.Certify.Construction.Inputs
public import CertiLean.Tactic.Certify.Route.MixedConstruction

/-! # Constructor trees returned directly or through a closed helper

The plan records how to reconstruct the source result. The execution
proof independently checks the recorded code against those images,
including the actual operands of any full application.
-/

public meta section
namespace CertiLean.Tactic.Certify.Construction
open Lean Meta Compiler.LCNF CertiLean.EndToEnd Closing.Input CertiLean.Source.Claim

/-- The arguments of a constructor can themselves be newly allocated. -/
inductive Tree where
  | argument (path : Path)
  | node (info : CtorInfo) (fields : Array Tree)

/-- Source paths actually needed by this decoder. -/
partial def Tree.paths : Tree → List Path
  | .argument path => [path]
  | .node _ fields => fields.toList.flatMap Tree.paths

/-- Recover the constructor expression and the entry parameters requiring
a heap object for an unchecked increment. -/
private def read (locals : List (FVarId × Tree)) (heap : List Path) :
    Code .impure → Option (Tree × List Path)
  | .inc x _ checked persistent next => do
    if !checked && !persistent then
      if let some (.argument i) := locals.lookup x then
        return ← read locals (i :: heap) next
    read locals heap next
  | .let l next => do
    let tree ← match l.value with
      | .ctor c args => do
        guard (c.usize == 0 && c.ssize == 0)
        let fields ← args.mapM fun arg => do
          let .fvar x := arg | none
          locals.lookup x
        pure (Tree.node c fields)
      | .oproj i x => do
        let some (.argument path) := locals.lookup x | none
        pure (Tree.argument { path with slots := path.slots ++ [i] })
      | _ => none
    read ((l.fvarId, tree) :: locals) heap next
  | .return x => do return (← locals.lookup x, heap)
  | _ => none

/-- The worker's formal arguments, in terms of the original parameters.
The caller may pass a literal erased argument. -/
structure Worker where
  name : Name
  args : Array (Option Nat)
  fuel : Nat

/-- Inspect a body at the point where the allocation or switch occurs.
`args` always points back to the original entry, including erased slots. -/
structure Body where
  params : Array (Param .impure)
  args : Array (Option Nat)
  code : Code .impure
  fuel : Nat
  worker? : Option Worker

/-- Follow a single full application whose result is returned directly. -/
def body? (recording : Recording) (d : Decl .impure) : Option Body := do
  let .code code := d.value | none
  let fuel := code.size + 1
  if let .let l (.return y) := code then
    if let .fap name xs := l.value then
      guard (y == l.fvarId)
      let args ← xs.mapM fun arg => do
        match arg with
        | .erased => return none
        | .fvar x => return some (← d.params.findIdx? (·.fvarId == x))
        | _ => none
      let callee ← recording.internalized.declarations.find? (·.name == name)
      guard (args.size == callee.params.size)
      let .code body := callee.value | none
      let worker := { name, args, fuel := body.size + 1 : Worker }
      return ⟨callee.params, args, body, fuel, some worker⟩
  return ⟨d.params, (Array.range d.params.size).map some, code, fuel, none⟩

/-- Keep the correspondence between the selected fields and the entry,
even in an alternative of a worker with reordered arguments. -/
def Body.output? (body : Body) (code : Code .impure) (allowField := false) :
    Option (Tree × List Path) := do
  let locals := (body.params.zip body.args).toList.filterMap fun (p, i) =>
    i.map fun j => (p.fvarId, Tree.argument { index := j })
  let (result, heap) ← read locals [] code
  guard (allowField || body.worker?.isSome || result matches .node ..)
  return (result, heap)

/-- A candidate constructor expression with its source paths. -/
structure Plan where
  result : Tree
  heap : List Path
  body : Body

/-- Projections execute with the inline header used by the reached refinement. -/
def Plan.projected (plan : Plan) : Bool :=
  (plan.result.paths ++ plan.heap).any fun p => !p.slots.isEmpty

/-- Standalone constructor sequences must return an allocated object. -/
def plan? (recording : Recording) (d : Decl .impure) : Option Plan := do
  let body ← body? recording d
  let (result, heap) ← body.output? body.code
  let .node c _ := result | none
  guard (!c.isScalar)
  return { result, heap, body }

/-- Lean stores computed fields in a separate implementation type. Its
nullary constructors still have no slots. Check both constructor tags
and arities before using the corresponding source constructor. -/
private def scalarImplementation (info : CtorInfo) (ctor : ConstructorVal) : MetaM Bool := do
  unless info.isScalar && ctor.numFields == 0 && info.name == ctor.name ++ `_impl &&
      Compiler.getImplementedBy? (← getEnv) ctor.name == some (ctor.name ++ `_override) do
    return false
  let impl ← getConstInfoCtor info.name
  return impl.numFields == 0 && impl.cidx == ctor.cidx && impl.induct == ctor.induct ++ `_impl

/-- Match the source constructor, descending only through wrappers whose
data field is retained directly. A source field erased because it is a
type former cannot serve as evidence for a retained result. -/
private partial def operands (info : CtorInfo) (value : Expr) : MetaM (Name × Array Expr) := do
  let body ← whnf value
  let some head := body.getAppFn.constName? | throwError "expected a source constructor"
  let ctor ← getConstInfoCtor head
  let xs := body.getAppArgs
  unless info.name == head || (← scalarImplementation info ctor) do
    let outer ← hasTrivialStructure? ctor.induct
    let some wrap := outer <|> (← hasTrivialImpureStructure? ctor.induct)
      | throwError "expected {info.name} in {body}"
    let some inner := xs[ctor.numParams + wrap.fieldIdx]? | throwError "missing wrapper field"
    return ← operands info inner
  unless ctor.cidx == info.cidx do throwError "unexpected constructor tag"
  let mut stored := #[]
  for x in xs.extract ctor.numParams xs.size do
    let type ← inferType x
    if ← isProp type then continue
    if type.isAppOf ``ST.Internal.Void then continue
    if ← isTypeFormerType type then throwError "erased type former"
    stored := stored.push x
  return (head, stored)

/-- Recursively give each operand its own decoder before constructing the
decoder for its parent. The packer checks wrappers, dependent proof slots
and the original source indices at each level. -/
partial def Tree.represent (vs : List (Path × Expr))
    (pack : Name → Expr → Nat → Expr → MetaM (Expr × Expr))
    (value : Expr) : Tree → MetaM Expr
  | .argument path => do
    let some v := vs.lookup path | throwError "missing represented field"
    return v
  | .node info children => do
    let (ctor, xs) ← operands info value
    unless xs.size == children.size do throwError "unexpected number of stored fields"
    let mut payload := mkConst ``ConstructorFields.nil
    let mut roots := []
    for (x, child) in (xs.zip children).reverse do
      let field ← child.represent vs pack x
      payload ← mkAppM ``ConstructorFields.cons #[field, payload]
      roots := (← mkAppM ``ObjectArgument.root #[field]) :: roots
    let (fields, rebuild) ← pack ctor value xs.size payload
    let tag := mkRawNatLit info.cidx
    let limits := mkConst ``RuntimeLimits.lean64
    let layout ← mkEqRefl (← mkAppM ``ConstructorFields.images #[fields])
    if info.isScalar then
      let small ← mkDecideProof (← mkAppM ``LT.lt #[tag, mkApp (mkConst ``Runtime.smallNatBound) limits])
      mkAppM ``ConstructorFields.nullary #[fields, layout, tag, small, rebuild]
    else
      let shape := mkApp2 (mkConst ``Image.treeInfo) tag (mkRawNatLit xs.size)
      let ready ← mkDecideProof (← unfoldDefinition (← mkAppM ``CtorReady #[limits, shape]))
      mkAppM ``ConstructorFields.argument #[fields, ← mkListLit (mkConst ``RootImage) roots,
        layout, tag, ready, rebuild]

/-- Build the proof of the final return or the exact tail application. -/
private def finish (ns : Name) (p : Expr) (roots : Array Expr) (image : Expr)
    (worker? : Option Worker) : MetaM (Expr × Expr) := do
  let done := mkApp (mkConst ``Traversal.Exit.done) image
  let some worker := worker? | return (done, ← mkEqRefl image)
  let (``CertiLean.Runtime.Primitives.closeCalls, #[members, base]) := p.getAppFnArgs
    | throwError "the worker needs a closed program"
  let sub := ns ++ `callee ++ worker.name
  let input := mkConst (sub ++ `input)
  let shaped := (← getEnv).contains (ns ++ `shapes)
  let decl := if shaped then mkConst (sub ++ `declaration) else
    mkApp (mkConst ``Closing.Input.declaration) input
  let code := if shaped then mkConst (sub ++ `code) else mkApp (mkConst ``Closing.Input.code) input
  let ty ← inferType decl
  let first := mkApp3 (mkConst ``List.Mem.head [.zero]) ty decl (← mkListLit ty [])
  let member ← if shaped then pure first
    else mkAppM ``List.Mem.tail #[mkConst (ns ++ `declaration), first]
  let body ← mkEqRefl (← mkAppM ``DeclValue.code #[code])
  let passed ← worker.args.toList.mapM fun i => do
    if let some j := i then return ← mkAppM ``Subtype.val #[roots[j]!]
    return mkApp (mkConst ``Image.tagged) (mkRawNatLit 0)
  let inputs ← mkListLit (mkConst ``Image) passed
  let arity ← mkEqRefl (mkRawNatLit passed.length)
  let step ← mkEqRefl (← mkAppM ``Option.some #[done])
  let proof := mkAppN (mkConst ``Traversal.worker) #[base, members, decl, code, member, body,
    mkRawNatLit worker.fuel, inputs, image, arity, step]
  return (← mkAppM ``Traversal.Exit.invoke #[toExpr worker.name, inputs], proof)

/-- The whole entry proof, including the helper body and its actual
arguments. This same witness applies to ordinary and shaped callers. -/
def Body.evidence (body : Body) (ns : Name) (p : Expr) (inputs : Array Expr)
    (roots field : Expr) : MetaM Expr := do
  let input := mkConst (ns ++ `input)
  let decl := mkApp (mkConst ``Closing.Input.declaration) input
  let params ← mkAppM ``Array.toList #[← mkAppM ``Signature.params
    #[← mkAppM ``Decl.toSignature #[decl]]]
  let code := mkApp (mkConst ``Closing.Input.code) input
  let images := mkApp (mkConst ``rootImages) roots
  let fit := mkApp (mkConst ``rootImages_fit) roots
  let image ← mkAppM ``ObjectArgument.image #[field]
  let (exit, run) ← finish ns p inputs image body.worker?
  let step ← mkEqRefl (← mkAppM ``Option.some #[exit])
  return mkAppN (mkConst ``ImageProof.traverse)
    #[p, params, images, fit, code, image, mkRawNatLit body.fuel, exit, step, run]

/-- With mixed inputs, start from the visible fields only. Both direct
and forwarded proofs check the actual parameter slots of the entry. -/
def Body.mixed (body : Body) (ns : Name) (mask ids p graph runs sig : Expr)
    (inputs : Array Expr) (field value : Expr) (shaped := false) : MetaM Expr := do
  let input := mkConst (ns ++ `input)
  let decl := mkApp (mkConst ``Closing.Input.declaration) input
  let params ← mkAppM ``Array.toList #[← mkAppM ``Signature.params
    #[← mkAppM ``Decl.toSignature #[decl]]]
  let code := mkApp (mkConst ``Closing.Input.code) input
  let roots ← mkListLit (mkConst ``FieldLayout.Root) inputs.toList
  let views := mkApp2 (mkConst ``FieldLayout.views) mask roots
  let image ← mkAppM ``ObjectArgument.image #[field]
  let step ← mkEqRefl (← mkAppM ``Option.some #[image])
  let proof ← if let some worker := body.worker? then do
      let (``CertiLean.Runtime.Primitives.closeCalls, #[members, base]) := p.getAppFnArgs
        | throwError "the worker needs a closed program"
      pure (mkAppN (mkConst ``FieldLayout.Checked.call)
        #[base, members, params, views, code, image, mkRawNatLit worker.fuel, step])
    else pure (mkAppN (mkConst ``FieldLayout.Checked.here)
      #[p, params, views, code, image, mkRawNatLit body.fuel, step])
  let ctx ← if shaped then mkAppM ``Option.some #[mkConst (ns ++ `shapes)]
    else mkAppOptM ``Option.none #[some (mkConst ``CertiLean.Simulation.Concrete.Heap.ShapeContext)]
  let ty ← inferType value
  let some u := (← getLevel ty).dec | throwError "expected Type"
  let arity ← mkEqRefl (mkRawNatLit inputs.size)
  return mkAppN (mkConst ``Mixed.construct [u])
    #[input, mask, ids, p, ctx, graph, runs, sig, roots, arity, ← mkEqRefl (mkConst ``Bool.true),
      ty, value, field, value, ← mkEqRefl value, proof]

/-- Link the verified traversal to this entry's Clight execution. -/
def Plan.prove (plan : Plan) (ns : Name) (inputs : Array Expr) (field value : Expr)
    (mixed? : Option (Expr × Expr)) : MetaM Expr := do
  let input := mkConst (ns ++ `input)
  let ctor := if mixed?.isSome then ``Mixed.Closed.mk else ``TreeCheck.mk
  let graph ← checkedRecord (mkApp (mkConst ctor) input)
  let runs ← if (← getEnv).contains (ns ++ `refines_reached) then
      pure (mkConst (ns ++ `refines_reached))
    else mkAppM ``ModuleCallRefinesAt.reachedRuns #[mkConst (ns ++ `refines)]
  let p := (← inferType runs).getAppArgs[3]!
  let runs := if plan.projected then
      mkApp4 (mkConst ``retainedHeader) input (mkConst (ns ++ `inline_closure)) p runs
    else runs
  let args := (← inferType runs).getAppArgs
  if let some (mask, sig) := mixed? then
    return ← plan.body.mixed ns mask args[2]! p graph runs sig inputs field value
  let roots ← mkListLit (mkConst ``RootImage) inputs.toList
  let images := mkApp (mkConst ``rootImages) roots
  let fit := mkApp (mkConst ``rootImages_fit) roots
  let ty ← inferType value
  let some u := (← getLevel ty).dec | throwError "expected Type"
  let arity ← mkEqRefl (mkRawNatLit inputs.size)
  let forest := mkApp2 (mkConst ``Forest.images) images fit
  let proof ← plan.body.evidence ns p inputs roots field
  return mkAppN (mkConst ``TreeCheck.project [u])
    #[input, graph, args[2]!, p, runs, forest, arity, ty, value,
      field, value, ← mkEqRefl value, proof]

end CertiLean.Tactic.Certify.Construction
